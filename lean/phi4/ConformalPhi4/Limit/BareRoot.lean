import ConformalPhi4.Limit.BareWard

/-! 下端的卷积因子回到裸坐标，根变量仍在末层。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
variable {s Δ Λ l : ℝ} (D : DCutoff)

def bareRoot (D : DCutoff) (Δ s : ℝ) (z : E3) :=
  scl (s^Δ) s (rootDir D (euclid z))

def rootFactor (D : DCutoff) (l α : ℝ) (b : R3) (z : E3) :=
  (rootNorm D)^2 * coeff α b (l • euclid z)

def rootKernel (D : DCutoff) (Δ s l α : ℝ) (b : R3) (x y z : E3) :=
  rootFactor D l α b z * ((bareRoot D Δ s z : E3 → ℝ) x * (bareRoot D Δ s z : E3 → ℝ) y)

lemma bareRoot_eval (Δ s : ℝ) (z x : E3) :
    (bareRoot D Δ s z : E3 → ℝ) x =
      s^Δ * ((rootNorm D)⁻¹ * D.g (s • euclid x - euclid z)) := by
  rw [bareRoot,scl_apply,← map_smul euclid]; rfl

lemma bareRoot_support {x z : E3} (h : (bareRoot D Δ s z : E3 → ℝ) x ≠ 0) :
    ‖s • x-z‖ ≤ 1/2 := rootDir_support D (right_ne_zero_of_mul h)

lemma bareRoot_cs (Δ : ℝ) (hs : 0 < s) (z : E3) : Cs (bareRoot D Δ s z) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 ((1/2+‖z‖)/s)) fun x hx => ?_
  by_contra hn
  have h := bareRoot_support D hn
  have ht := norm_sub_norm_le (s • x) z
  rw [norm_smul,Real.norm_of_nonneg hs.le] at ht
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hs,mul_comm]; linarith

lemma bareRoot_link (hs : 0 < s) {x y z : E3} (α : ℝ) (b : R3)
    (h : rootKernel D Δ s l α b x y z ≠ 0) : ‖x-y‖ ≤ s⁻¹ ∧ ‖s • x-z‖ ≤ 1/2 := by
  have hx := bareRoot_support D (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have hy := bareRoot_support D (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ⟨?_,hx⟩
  have hv := norm_sub_le (s • x-z) (s • y-z)
  rw [sub_sub_sub_cancel_right,← smul_sub,norm_smul,Real.norm_of_nonneg hs.le] at hv
  rw [← one_div,le_div_iff₀ hs,mul_comm]; linarith

lemma rootKernel_cont (Δ s l α : ℝ) (b : R3) :
    Continuous (fun p : (E3 × E3) × E3 => rootKernel D Δ s l α b p.1.1 p.1.2 p.2) := by
  simp only [rootKernel,rootFactor,coeff,bareRoot_eval]
  have := D.smooth.continuous
  fun_prop

lemma rootKernel_int (Δ : ℝ) (hs : 0 < s) (l α : ℝ) (b : R3) (x y : E3) :
    Integrable (rootKernel D Δ s l α b x y) := by
  have hc : Continuous (rootKernel D Δ s l α b x y) := by
    have := D.smooth.continuous
    change Continuous (fun z => rootKernel D Δ s l α b x y z)
    simp only [rootKernel,rootFactor,coeff,bareRoot_eval]; fun_prop
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (s • x) (1/2)) fun z hz => ?_)
  exact by_contra fun hn => hz (Metric.mem_closedBall.mpr (by
    rw [dist_comm,dist_eq_norm]; exact (bareRoot_link D hs α b hn).2))

lemma rootKernel_eq (Δ : ℝ) (hs : 0 < s) (he : l*s = Λ⁻¹) (α : ℝ) (b : R3) (x y : E3) :
    (∫ z, rootKernel D Δ s l α b x y z) = endKernel D Δ Λ s (coeff α b) x y := by
  have h := root_expansion D α l b (s • x) (s • y)
  rw [map_smul euclid,map_smul euclid,smul_smul,smul_smul,he,← smul_sub,map_smul euclid] at h
  rw [endKernel,physPoint,physPoint,mul_left_comm _ (s^(2*Δ)),h,← integral_const_mul,← int_R3]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [rootKernel,rootFactor,bareRoot,scl_apply]
  rw [show euclid (WithLp.ofLp z) = z from rfl,two_mul,Real.rpow_add hs]
  ring

lemma rootKernel_nn (Δ : ℝ) (hs : 0 < s) (l : ℝ) (x y z : E3) :
    0 ≤ rootKernel D Δ s l 1 0 x y z := by
  simp only [rootKernel,rootFactor,coeff_dil,mul_one,bareRoot_eval]
  have hp := rootNorm_pos D
  exact mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (D.nonneg _)))
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (D.nonneg _))))

lemma rootKernel_mass (Δ : ℝ) (hs : 0 < s) (ht : s ≤ 1) (he : l*s = Λ⁻¹)
    (α : ℝ) (b : R3) (x y : E3) :
    (∫ z, ‖rootKernel D Δ s l α b x y z‖) ≤
      polyCost α (l • b) * 4 * (s^(2*Δ) * D.supD []) * tubeWeight s (x,y) := by
  let B := polyCost α (l • b) * 4 * tubeWeight s (x,y)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (polyCost_nn ..) (by norm_num)) (tubeWeight_nn _ _)
  have H (z) : ‖rootKernel D Δ s l α b x y z‖ ≤ B * rootKernel D Δ s l 1 0 x y z := by
    by_cases hz : rootKernel D Δ s l α b x y z = 0
    · rw [hz,norm_zero]; exact mul_nonneg hB (rootKernel_nn D Δ hs l x y z)
    obtain ⟨hx,hy⟩ := bareRoot_link D hs α b hz
    have ha : ‖z‖ ≤ ‖x‖ + 1/2 := by
      have hu := norm_sub_norm_le z (s • x)
      rw [norm_sub_rev,norm_smul,Real.norm_of_nonneg hs.le] at hu
      linarith [mul_le_of_le_one_left (norm_nonneg x) ht]
    have hg : growth2 z ≤ 4 * tubeWeight s (x,y) := by
      simp only [tubeWeight,if_pos hx]
      have h1 : 1+‖z‖ ≤ 2*(1+‖x‖) := by linarith [norm_nonneg x]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      unfold growth2; nlinarith [sq_nonneg (1+‖y‖)]
    have e : rootKernel D Δ s l α b x y z =
        coeff α (l • b) (euclid z) * rootKernel D Δ s l 1 0 x y z := by
      simp only [rootKernel,rootFactor,coeff_dil,mul_one]
      rw [show coeff α b (l • euclid z) = coeff α (l • b) (euclid z) by
        rw [coeff,coeff,real_inner_smul_left,real_inner_smul_right]]
      ring
    rw [e,norm_mul,Real.norm_of_nonneg (rootKernel_nn D Δ hs l x y z),Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((coeff_abs ..).trans ?_) (rootKernel_nn D Δ hs l x y z)
    unfold B; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg (polyCost_nn ..)
  refine (integral_mono (rootKernel_int D Δ hs l α b x y).norm
    ((rootKernel_int D Δ hs l 1 0 x y).const_mul B) H).trans ?_
  rw [integral_const_mul,rootKernel_eq D Δ hs he,endKernel,coeff_dil]
  simp only [show (1+1:ℝ)/2 = 1 by norm_num,one_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (u_bound D _)) (by positivity)) hB).trans_eq (by unfold B; ring)

end
end ConformalPhi4.Limit
