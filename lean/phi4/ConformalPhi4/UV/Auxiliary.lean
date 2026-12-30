import ConformalPhi4.UV.Drift
import ConformalPhi4.Volume.Split

/-! §8 式 auxcov。去掉层 m 及更粗的涨落，仍在最初的裸坐标计算。
两项卷积分别书写，未磨光协方差在原点的代表不影响积分。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV
open BMS
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace Aux

def full (d : CD) : E3 → ℝ :=
  Cov141.sm volume (Cov141.cv volume d.ρ) 1 (fullUnsmoothedCovariance d)

def low (d : CD) (l : ℝ) : E3 → ℝ :=
  Cov141.sm volume (Cov141.cv volume d.ρ) 1
    (Cov141.PU (2*d.Δ) (Cov141.cv volume d.g) 0 l⁻¹)

def covariance (d : CD) (l : ℝ) (x : E3) := full d x - low d l x

def bands (d : CD) (L m : ℕ) (x : E3) :=
  ∑ j ∈ range m, (((L:ℝ)^j)^(-d.Δ))^2 * noiseGamma d L j (((L:ℝ)^j)⁻¹ • x)

lemma scale_sq {r : ℝ} (hr : 0 < r) (d : CD) :
    (r^(-d.Δ))^2 = r^(-(2*d.Δ)) := by
  rw [← Real.rpow_mul_natCast hr.le]
  congr 1
  push_cast
  ring

lemma telescope (d : CD) {L : ℕ} (hl : 1 ≤ L) (m : ℕ) (x : E3) :
    noiseCovariance d L 0 x = bands d L m x +
      ((L:ℝ)^m)^(-(2*d.Δ)) * noiseCovariance d L m (((L:ℝ)^m)⁻¹ • x) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hl
  induction m with
  | zero => simp [bands]
  | succ m ih =>
    rw [ih,noiseCovariance_split d hl m]
    unfold bands
    rw [sum_range_succ,scale_sq (pow_pos hp _) d,pow_succ,Real.mul_rpow
      (pow_pos hp _).le hp.le,mul_inv,smul_smul,mul_comm (L:ℝ)⁻¹]
    ring

lemma rescaled_low (d : CD) {l : ℝ} (hl : 0 < l) (x : E3) :
    l^(-(2*d.Δ)) * Cov141.Ck volume (2*d.Δ) (Cov141.cv volume d.g)
      (Cov141.cv volume d.ρ) l⁻¹ (l⁻¹ • x) = low d l x := by
  rw [low,Cov141.Ck,Cov141.sm,Cov141.sm,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_left_comm,one_smul,← smul_sub,Cov141.PU_scale hl le_rfl zero_le_one,zero_div,one_div]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

theorem prefix_eq (O : Orbit P e) {m : ℕ} (hm : 0 < m) (x : E3) :
    bands O.S.D P.L m x = covariance O.S.D ((P.L:ℝ)^m) x := by
  have he := telescope O.S.D P.odd.pos m x
  have hp := pow_pos (zero_lt_one.trans P.L1) m
  have hh := noiseCovariance_pos_eq_Ck O.S.D O.S.par P.odd P.L180 O.S.delta_bounds.1
    O.S.delta_bounds.2 O.S.M.uok O.S.M.wok hm.ne'
  rw [noiseCovariance_zero_eq_sm,hh,rescaled_low _ hp] at he
  exact eq_sub_of_add_eq he.symm

theorem low_limit (O : Orbit P e) :
    Tendsto (fun m : ℕ => low O.S.D ((P.L:ℝ)^m)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  let d := O.S.D
  have hh : 1 ≤ 2*d.Δ := by linarith [show 7/10 ≤ d.Δ from O.S.delta_bounds.1]
  have hl := tendsto_rpow_neg_atTop (show (0:ℝ) < 2*d.Δ by linarith)
  have h := (hl.comp (tendsto_pow_atTop_atTop_of_one_lt P.L1)).mul_const (N.W*N.U)
  rw [zero_mul] at h
  change Tendsto (fun m : ℕ => low d ((P.L:ℝ)^m) x) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h
  have hp := pow_pos (zero_lt_one.trans P.L1) m
  rw [Real.norm_eq_abs,← rescaled_low _ hp,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact mul_le_mul_of_nonneg_left (Cov141.lemma_14_1_c0 O.S.M.uok O.S.M.wok hh _ _)
    (Real.rpow_pos_of_pos hp _).le

end Aux
end
end ConformalPhi4.Flow.FC.UV
