import ConformalPhi4.Volume.Shell
import ConformalPhi4.TheoremDAutonomous

/-! Splitting the periodized covariance into two successive bands. The fine
band uses the larger number of periods, even when the coarse depth is zero. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff

variable {L n m q : ℕ} {Δ : ℝ} {D : DCutoff}

def index (L m q : ℕ) := period L m q - 3

theorem period_real (L m q : ℕ) : (period L m q : ℝ) = side L m q := by
  simp [period,side]

theorem index_side (hL : 1 ≤ L) (n m q : ℕ) :
    side L n (index L m q) = side L (n+m) q := by
  have hh : 3 ≤ period L m q := le_trans (by omega) (period_ge hL m q)
  unfold side index
  rw [Nat.cast_sub hh,period_real,side,pow_add]
  push_cast; ring

lemma side_positive (hL : 1 ≤ L) (m q : ℕ) : 0 < side L m q := by
  unfold side
  have : 0 < L := hL
  positivity

theorem images_summable (D : DCutoff) (Δ : ℝ) {s a : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1) (ha : 0 < a) (x : R3) :
    Summable (fun z : Grid => D.P Δ s 1 (x + shift a z)) := by
  let k := fun x : E3 => D.P Δ s 1 (WithLp.toLp 2 x)
  have hk : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (1/s)) fun y hy => ?_
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
    apply D.P_support _ _ hs.le hs'
    rw [mul_comm,← div_le_iff₀ hs]
    exact hy.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (WithLp.toLp 2 y : R3) i)
  obtain ⟨S,hS⟩ := finite_images ha hk (WithLp.ofLp x)
  exact summable_of_ne_finset_zero (s := S)
    (fun z hz => hS z hz _ (Metric.mem_ball_self zero_lt_one))

theorem split_kernel (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (D : DCutoff) (n m : ℕ) (x : R3) :
    D.P Δ ((L:ℝ)^(n+m))⁻¹ 1 x = (((L:ℝ)^n)^(-Δ))^2 *
      D.P Δ ((L:ℝ)^m)⁻¹ 1 (((L:ℝ)^n)⁻¹ • x) + D.P Δ ((L:ℝ)^n)⁻¹ 1 x := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have ht := pow_pos (zero_lt_one.trans_le hl) n
  rw [← Real.rpow_mul_natCast ht.le,show -Δ * ↑(2:ℕ) = -(2*Δ) by push_cast; ring]
  unfold DCutoff.P
  rw [Cov141.PU_scale ht (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hl)),
    one_div,Cov141.PU_add hd D.u_cont _ _ _ x,pow_add,mul_inv,div_eq_mul_inv,
    mul_comm ((L:ℝ)^m)⁻¹]

lemma scale_shift (hL : 1 ≤ L) (n m q : ℕ) (x y : R3) (z : Grid) :
    ((L:ℝ)^n)⁻¹ • (x-y+shift (side L (n+m) q) z) =
      ((L:ℝ)^n)⁻¹ • x - ((L:ℝ)^n)⁻¹ • y + shift (side L m q) z := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  rw [smul_add,smul_sub,shift,smul_smul,shift]
  congr 2
  unfold side
  rw [pow_add]; field_simp

theorem split_covariance (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) {γ μ ν : Measure Sm}
    (hg : D.Gaussian Δ L (n+m) q γ) (hc : D.Gaussian Δ L m q μ)
    (hf : D.Gaussian Δ L n (index L m q) ν) (x y : R3) :
    (∫ φ, eval φ x * eval φ y ∂γ) = (((L:ℝ)^n)^(-Δ))^2 *
      (∫ φ, eval φ (((L:ℝ)^n)⁻¹ • x) * eval φ (((L:ℝ)^n)⁻¹ • y) ∂μ) +
      ∫ ζ, eval ζ x * eval ζ y ∂ν := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  have H (j k : ℕ) (r : R3) := images_summable D Δ (inv_pos.mpr (pow_pos hp j))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl)) (side_positive hL k q) r
  rw [hg.2.2.2.1,hc.2.2.2.1,hf.2.2.2.1,index_side hL,← tsum_mul_left,
    ← ((H m m _).mul_left _).tsum_add (H n (n+m) _)]
  exact tsum_congr fun z => by rw [split_kernel hL hd D n m,scale_shift hL]

end
end ConformalPhi4.Volume
