import ConformalPhi4.BMSOrbitEst
import ConformalPhi4.EnR
import ConformalPhi4.Eps157
import ConformalPhi4.TheoremFPremises

/-! 固定 ε 之前的胞腔尾界常数。 -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

namespace Plan
variable (P : Plan N)

def kernelCap (l : List (Fin 3)) : ℝ :=
  √((supAbs (pw l N.r) * (N.tmax * n1 N.G))^2 * (P.L:ℝ)^2) +
    n1 N.r * (N.tmax * supAbs (pw l N.G)) * √(P.L:ℝ)

def floorLam : ℝ :=
  (4 * (P.L:ℝ)^6 * nw 8 ^ 2 * (1 + ∑ l ∈ wds 8, P.kernelCap (FC.d3 ++ l)^2))⁻¹

def costG : ℝ :=
  let m := N.tmin * ∫ x, (N.G : E3 → ℝ) x
  let n := n1 N.r
  let L := (P.L:ℝ)
  2 * (4 * L^9 * (216*n/m)^2 + (3*L)^3 * (54*L^3) * (576*n*SD.Ce 6*L^2/m)^2)

theorem floor_pos : 0 < P.floorLam := by
  have h := nw_pos 8
  have hl := zero_lt_one.trans P.L1
  have hs : 0 ≤ ∑ l ∈ wds 8, P.kernelCap (FC.d3 ++ l)^2 := sum_nonneg fun _ _ => sq_nonneg _
  exact inv_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hl 6)) (pow_pos h 2))
    (add_pos_of_pos_of_nonneg one_pos hs))

theorem costG_nn : 0 ≤ P.costG := by
  unfold costG
  dsimp only
  positivity

end Plan

namespace Stage

variable (S : Stage P e)

theorem delta_bounds : S.D.Δ ∈ Set.Icc (7/10:ℝ) (3/4) := by
  rw [S.M.delta]
  unfold scalingDimension
  exact ⟨by linarith [S.sm.range.2],by linarith [S.sm.range.1]⟩

/-- 入口尺度。有限的几何窗口由极限证明另行构造。 -/
def sd (r a : ℝ) (hr : 1 ≤ r) : SD where
  D := S.D
  L := P.L
  J := 0
  N := 6
  ϱ := r
  Am := a * S.rg.h
  ρ₀ := 0
  M := 0
  Mc := 1
  Ds := ∅
  odd := P.odd
  large := P.L180
  ϱ1 := hr
  hM := by simp
  hMc := le_rfl
  Δ1 := S.delta_bounds.1
  LK := normalized_cd_LK S.M.mass P.LK

theorem kernel_cap (l : List (Fin 3)) : S.D.Ck P.L l ≤ P.kernelCap l := by
  obtain ⟨t,ht,hg⟩ := S.M.factor
  have hp := N.tpos.le.trans ht.1
  have hr : S.D.sρ l ≤ supAbs (pw l N.r) := by rw [sρ,S.M.rho]
  have hb : n1 S.D.g ≤ N.tmax * n1 N.G := by
    rw [hg,n1_smul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right ht.2 (n1_nonneg _)
  exact Ck_uniform P.odd.pos l S.delta_bounds hr hb
    (show n1 S.D.ρ ≤ n1 N.r by rw [S.M.rho]) (sg_scale_le hp ht.2 hg N.gc l)

theorem mass_g : N.tmin * (∫ x, (N.G : E3 → ℝ) x) ≤ S.D.ig := by
  obtain ⟨t,ht,hg⟩ := S.M.factor
  have he : S.D.ig = t * ∫ x, (N.G : E3 → ℝ) x := by
    rw [ig,hg,← integral_const_mul]
    rfl
  rw [he]
  exact mul_le_mul_of_nonneg_right ht.1 N.gm.le

variable (r a : ℝ) (hr : 1 ≤ r)

theorem lam_lower : P.floorLam ≤ lam (S.sd r a hr) := by
  have ht : ∀ l, 0 ≤ S.D.Ck P.L l := fun l => by unfold CD.Ck; positivity
  change P.floorLam ≤ S.D.lam0 P.L 8
  unfold Plan.floorLam lam0
  apply inv_anti₀
  · have hn := nw_pos 8
    have hl := zero_lt_one.trans P.L1
    have hs : 0 ≤ ∑ l ∈ wds 8, S.D.Ck P.L (FC.d3 ++ l)^2 := sum_nonneg fun _ _ => sq_nonneg _
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hl 6)) (pow_pos hn 2))
      (add_pos_of_pos_of_nonneg one_pos hs)
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun l _ =>
      pow_le_pow_left₀ (ht _) (S.kernel_cap _) 2)) (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (sq_nonneg _))

set_option maxHeartbeats 700000 in
theorem cg_upper : cg 0 (K0 (S.sd r a hr)) ≤ P.costG := by
  let m := N.tmin * (∫ x, (N.G : E3 → ℝ) x)
  have hp : 0 < m := mul_pos N.tpos N.gm
  have hc := zero_lt_one.trans_le (SD.Ce_spec 6).1
  have hn := n1_nonneg N.r
  have he (B : ℝ) (hB : 0 ≤ B) : (B / S.D.ig)^2 ≤ (B / m)^2 :=
    pow_le_pow_left₀ (div_nonneg hB S.D.g1.le) (div_le_div_of_nonneg_left hB hp S.mass_g) 2
  change 2 * (4 * (P.L:ℝ)^9 * (216*n1 S.D.ρ/S.D.ig)^2 +
    (3*(P.L:ℝ))^3 * (54*(P.L:ℝ)^3) * (576*n1 S.D.ρ*SD.Ce 6*(P.L:ℝ)^2/S.D.ig)^2) ≤ _
  rw [S.M.rho]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (he _ (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (he _ (by positivity)) (by positivity))) (by norm_num)

end Stage
end
end ConformalPhi4.BMS
