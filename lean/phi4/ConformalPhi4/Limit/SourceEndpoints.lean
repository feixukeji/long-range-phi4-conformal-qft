import ConformalPhi4.Limit.ChartLimit

/-! 含显式源的两项只取用距源至多 s⁻¹ 的核，足够大的空间窗内没有边界误差。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (DD KK)

def endKernel (D : DCutoff) (Δ Λ s : ℝ) (σ : R3 → ℝ) (x y : E3) :=
  (σ (physPoint Λ x) + σ (physPoint Λ y))/2 * (s^(2*Δ) * D.u (s • euclid (x-y)))

def sourceTerm (j V : E3 → ℝ) (K : E3 → E3 → ℝ) :=
  ∫ p : E3 × E3, K p.1 p.2 * j p.1 * ((1/2:ℝ)*j p.2 - V p.2)

def LocallyBoundedField (V : E3 → ℝ) := Measurable V ∧ ∃ B, ∀ y, |V y| ≤ B

variable {a s Δ Λ : ℝ} {D : DCutoff} {f : Test} {V j : E3 → ℝ} {K : E3 → E3 → ℝ}
    (hd : 1 ≤ 2*Δ) (hs : 0 < s) (ht : s ≤ 1) (ha : 0 < a) (α : ℝ) (b : R3)

lemma endKernel_one (D : DCutoff) (Δ Λ : ℝ) (σ : R3 → ℝ) :
    endKernel D Δ Λ 1 σ = upperKernel D Λ σ := by
  funext x y; simp [endKernel,upperKernel]

lemma endKernel_cont (D : DCutoff) (Δ Λ s : ℝ) (α : ℝ) (b : R3) :
    Continuous (Function.uncurry (endKernel D Δ Λ s (coeff α b))) := by
  have := D.u_cont
  unfold Function.uncurry endKernel coeff physPoint
  fun_prop

include ht in
lemma window_inner (D : DCutoff) {x y : E3} (hx : ‖euclid x‖ ≤ a/8) (hy : ‖euclid y‖ ≤ a/8) :
    windowK D hd hs.le ha α (Λ⁻¹ • b) x y =
      endKernel D Δ Λ 1 (coeff α b) x y - endKernel D Δ Λ s (coeff α b) x y := by
  obtain ⟨ex,sx⟩ := truncated_inside ha α (Λ⁻¹ • b) hx
  obtain ⟨ey,sy⟩ := truncated_inside ha α (Λ⁻¹ • b) hy
  rw [windowK,Ward1.DD_conf (P_radial D hd hs.le ht) ?_,sx,sy,euler_shell D hd hs.le ht]
  · simp only [endKernel,coeff,physPoint,real_inner_smul_left,real_inner_smul_right,Real.one_rpow,one_mul,one_smul,mul_sub]
  simp only [ex,ey,sx,sy]
  exact conformal_dot α (Λ⁻¹ • b) x y

lemma endKernel_off (D : DCutoff) (Δ Λ : ℝ) (hs : 0 < s) (σ : R3 → ℝ) {x y : E3}
    (h : s⁻¹ < ‖x-y‖) : endKernel D Δ Λ s σ x y = 0 := by
  have ht : ‖x-y‖ ≤ ‖euclid (x-y)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => PiLp.norm_apply_le (euclid (x-y)) i
  have hu : 1 ≤ ‖s • euclid (x-y)‖ := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,← inv_mul_le_iff₀ hs,mul_one]
    exact h.le.trans ht
  simp only [endKernel,D.u_support _ hu,mul_zero]

include ht in
theorem window_source (D : DCutoff) {x y : E3} (hx : ‖euclid x‖ + 2*s⁻¹ ≤ a/8) :
    windowK D hd hs.le ha α (Λ⁻¹ • b) x y =
      endKernel D Δ Λ 1 (coeff α b) x y - endKernel D Δ Λ s (coeff α b) x y := by
  rcases le_or_gt ‖x-y‖ s⁻¹ with h|h
  · have h₁ : ‖euclid x - euclid y‖ ≤ 2*s⁻¹ := by
      rw [← map_sub]; exact (euclid_bound _).trans (by gcongr)
    apply window_inner hd hs ht ha α b
    · linarith [inv_pos.mpr hs]
    rw [norm_sub_rev] at h₁
    linarith [norm_sub_norm_le (euclid y) (euclid x)]
  have h' : ‖y-x‖ > s⁻¹ := by rw [norm_sub_rev]; exact h
  have h1 : (1:ℝ)⁻¹ < ‖x-y‖ := by
    rw [inv_one]; exact (one_le_inv₀ hs).mpr ht |>.trans_lt h
  rw [windowK,DD,window_range hd hs ht ha α _ _ x y h,window_range hd hs ht ha α _ _ y x h',
    endKernel_off _ _ _ zero_lt_one _ h1,endKernel_off _ _ _ hs _ h,add_zero,sub_zero]

lemma end_source_cs (D : DCutoff) (Δ Λ : ℝ) (hs : 0 < s) (α : ℝ) (b : R3)
    (hj : HasCompactSupport j) :
    HasCompactSupport (fun p : E3 × E3 => endKernel D Δ Λ s (coeff α b) p.1 p.2 * j p.1) := by
  obtain ⟨R,hR⟩ := hj.isBounded.subset_closedBall (0:E3)
  refine HasCompactSupport.intro (hj.isCompact.prod (isCompact_closedBall 0 (R+s⁻¹))) ?_
  rintro ⟨x,y⟩ h
  by_cases hx : x ∈ tsupport j
  · have hy : R+s⁻¹ < ‖y‖ := by
      by_contra! he
      exact h ⟨hx,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact he)⟩
    have hz := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at hz
    have ht : s⁻¹ < ‖x-y‖ := by rw [norm_sub_rev]; linarith [norm_sub_norm_le y x]
    simp only [endKernel_off D Δ Λ hs _ ht,zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

lemma source_integrable (hj : Ward1.BC j) (hv : LocallyBoundedField V)
    (hi : Integrable (fun p : E3 × E3 => K p.1 p.2 * j p.1)) :
    Integrable (fun p : E3 × E3 => K p.1 p.2 * j p.1 * (1/2*j p.2 - V p.2)) := by
  obtain ⟨B,hB⟩ := hj.bd
  obtain ⟨hv,C,hC⟩ := hv
  refine hi.mul_bdd (c := 1/2*B + C)
    (((hj.meas.comp measurable_snd).const_mul _).sub (hv.comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ (hC _))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left (hB _) (by norm_num)

lemma end_integrable (D : DCutoff) (Δ Λ : ℝ) (hs : 0 < s) (α : ℝ) (b : R3)
    (hj : Continuous j) (hc : HasCompactSupport j) (hv : LocallyBoundedField V) :
    Integrable (fun p : E3 × E3 => endKernel D Δ Λ s (coeff α b) p.1 p.2 *
      j p.1 * (1/2*j p.2 - V p.2)) :=
  source_integrable (Ward1.BC.ofCont hj hc) hv
    (((endKernel_cont D Δ Λ s α b).mul (hj.comp continuous_fst)).integrable_of_hasCompactSupport
      (end_source_cs D Δ Λ hs α b hc))

include ht in
lemma source_split (D : DCutoff) (hj : Continuous j) (hc : HasCompactSupport j)
    (hv : LocallyBoundedField V) (hjs : ∀ x, j x ≠ 0 → ‖euclid x‖ + 2*s⁻¹ ≤ a/8) :
    sourceTerm j V (windowK D hd hs.le ha α (Λ⁻¹ • b)) =
      sourceTerm j V (endKernel D Δ Λ 1 (coeff α b)) -
      sourceTerm j V (endKernel D Δ Λ s (coeff α b)) := by
  rw [sourceTerm,sourceTerm,sourceTerm,← integral_sub (end_integrable D Δ Λ zero_lt_one α b hj hc hv)
    (end_integrable D Δ Λ hs α b hj hc hv)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  by_cases h : j p.1 = 0
  · simp [h]
  rw [window_source hd hs ht ha α b D (hjs _ h),sub_mul,sub_mul]

end
end ConformalPhi4.Limit
