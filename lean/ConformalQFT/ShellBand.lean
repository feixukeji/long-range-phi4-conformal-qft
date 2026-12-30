import ConformalQFT.MeshWeighted

/-! The continuum band has scale-uniform bounds in the Schur estimates.
At distances greater than one the lower end of the length interval can
be raised on a neighborhood before differentiating. -/
namespace ConformalQFT.Lattice.Mesh.Band
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Shell
open scoped ENNReal SchwartzMap Real FourierTransform ContDiff Pointwise
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option Elab.async false

def band (F : ℝ → ℝ) (s L : ℝ) := limitKernel F s (Ioc 1 L)

variable {F : 𝓢(ℝ,ℝ)} {u : 𝓢(R3,ℝ)} {s L : ℝ}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))

private lemma scaled_integral (s : ℝ) (u : R3 → ℝ) {r : ℝ} (hr : 0 < r)
    (A : Set ℝ) (hA : A ⊆ Ioi 1) (x : R3) :
    (∫ t in r • A, t^(2*s-4)*u (t⁻¹ • x)) =
      r^(-(3-2*s)) * ∫ t in A, t^(2*s-4)*u (t⁻¹ • r⁻¹ • x) := by
  let f (t : ℝ) := t^(2*s-4)*u (t⁻¹ • x)
  have h := Measure.setIntegral_comp_smul_of_pos MeasureTheory.volume f A hr
  rw [Module.finrank_self,pow_one,smul_eq_mul] at h
  have hi : (∫ t in r • A, f t) = r * ∫ t in A, f (r*t) := by
    exact ((congrArg (r * ·) h).trans (mul_inv_cancel_left₀ hr.ne' _)).symm
  rw [hi,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hA (ae_restrict_mem measurableSet_Ioi)]
    with t ht
  have hp := zero_lt_one.trans (show 1 < t from ht)
  unfold f
  have ha : r * r^(2*s-4) = r^(-(3-2*s)) := by
    rw [show -(3-2*s) = 1+(2*s-4) by ring,Real.rpow_add hr,Real.rpow_one]
  rw [Real.mul_rpow hr.le hp.le,mul_inv_rev,mul_smul,← mul_assoc,← mul_assoc,ha,mul_assoc]

include he hu in
theorem split (hl : 1 ≤ L) (x : R3) :
    low F s x = band F s L x + L^(-(3-2*s))*low F s (L⁻¹ • x) := by
  have hp := zero_lt_one.trans_le hl
  have hs : s ∈ Icc (3/4:ℝ) (4/5) := ⟨he.1.le,he.2⟩
  let f (t : ℝ) := t^(2*s-4)*u (t⁻¹ • x)
  have hf : IntegrableOn f (Ioi 1) := by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:R3) ‖x‖).exists_bound_of_continuousOn
      u.continuous.continuousOn
    have h : IntegrableOn (fun t : ℝ => t^(2*s-4)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [he.2]) one_pos
    refine (h.mul_const M).mono' (by unfold f; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := (show 1 < t from ht).le
    have htp := zero_le_one.trans ht'
    rw [show f t = _ from rfl,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg htp _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg htp _)
    apply hM
    rw [mem_closedBall_zero_iff,norm_smul_of_nonneg (inv_nonneg.mpr htp)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht')
  have hh := scaled_integral s u hp (Ioi 1) (Subset.refl _) x
  rw [LinearOrderedField.smul_Ioi hp,mul_one] at hh
  simp only [low,band,target_formula hs hu (Subset.refl (Ioi 1)),
    target_formula hs hu Ioc_subset_Ioi_self,← hh]
  exact (congrArg (fun A => ∫ t in A, f t) (Ioc_union_Ioi_eq_Ioi hl).symm).trans
    (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
      (hf.mono_set (Ioi_subset_Ioi hl)))

include hu hz he in
lemma support (L : ℝ) {x : R3} (hx : L ≤ ‖x‖) : band F s L x = 0 := by
  rw [band,target_formula ⟨he.1.le,he.2⟩ hu Ioc_subset_Ioi_self]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hp := zero_lt_one.trans hr.1
  refine mul_eq_zero_of_right _ (hz _ ?_)
  rw [norm_smul_of_nonneg (by positivity),← div_eq_inv_mul,le_div_iff₀ hp]
  linarith [hr.2]

include hu hz he in
lemma zoom {r : ℝ} (hr : 1 ≤ r) {x : R3} (hx : r/128 < ‖x‖) (L : ℝ) :
    band F s L =ᶠ[𝓝 x] fun y => r^(-(3-2*s)) • band F s (L/r) (r⁻¹ • y) := by
  have hp := zero_lt_one.trans_le hr
  have hs : s ∈ Icc (3/4:ℝ) (4/5) := ⟨he.1.le,he.2⟩
  filter_upwards [(continuous_norm.tendsto x).eventually_const_lt hx] with y hy
  have h := scaled_integral s u hp (Ioc 1 (L/r)) Ioc_subset_Ioi_self y
  rw [LinearOrderedField.smul_Ioc hp,mul_one,mul_div_cancel₀ _ hp.ne'] at h
  simp only [band,target_formula hs hu Ioc_subset_Ioi_self,smul_eq_mul,← h]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left hr) ?_
  rintro t ⟨ht,ht'⟩
  have ht₀ := zero_lt_one.trans ht.1
  have ht₁ : t ≤ r := le_of_not_gt fun htr => ht' ⟨htr,ht.2⟩
  refine mul_eq_zero_of_right _ (hz _ ?_)
  rw [norm_smul_of_nonneg (by positivity),← div_eq_inv_mul,le_div_iff₀ ht₀]
  linarith

lemma plain (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (band F s L) x‖ ≤ C := by
  obtain ⟨A,hA,H⟩ := target_estimate F n
  have hb := derivativeCost_nonneg n
  refine ⟨derivativeCost n * A+1,by positivity,fun s hs L x => ?_⟩
  have he : s ∈ Icc (3/4:ℝ) (4/5) := ⟨hs.1.le,hs.2⟩
  have hi (m) := ((target_estimate F m).choose_spec.2 s he (Ioc 1 L) Ioc_subset_Ioi_self).2.1
  exact (angular_bound (measurable_mixture s (measurable_target F s) (Ioc 1 L)) hi n x).trans
    ((mul_le_mul_of_nonneg_left (H s he (Ioc 1 L) Ioc_subset_Ioi_self).2.2 hb).trans
      (le_add_of_nonneg_right zero_le_one))

lemma smooth (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (L : ℝ) :
    ContDiff ℝ ∞ (band F s L) := limit_smooth F ⟨hs.1.le,hs.2⟩ Ioc_subset_Ioi_self

include hu hz he in
lemma decay (n : ℕ) (L : ℝ) (x : R3) :
    ‖iteratedFDeriv ℝ n (band F s L) x‖ ≤
      (plain F n).choose * (max 1 ‖x‖)^(-(3-2*s+(n:ℝ))) := by
  have h := (plain F n).choose_spec.2 s he
  rcases le_total ‖x‖ 1 with hx|hx
  · rw [max_eq_left hx,Real.one_rpow,mul_one]; exact h L x
  let r := ‖x‖
  have hp := zero_lt_one.trans_le hx
  have hh := contDiff_infty.mp (smooth F he (L/r)) n
  have hh' : ContDiff ℝ n (fun y : R3 => band F s (L/r) (r⁻¹ • y)) :=
    hh.comp (show ContDiff ℝ n (fun y : R3 => r⁻¹ • y) by fun_prop)
  have hZ := zoom hu hz he hx (x := x) (by linarith) L
  rw [max_eq_right hx,(hZ.iteratedFDeriv ℝ n).self_of_nhds,
    iteratedFDeriv_const_smul_apply' hh'.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hh,smul_smul,norm_smul,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (by positivity)),
    ← Real.rpow_natCast,Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← Real.rpow_add hp,
    show -(3-2*s) + -(n:ℝ) = -(3-2*s+(n:ℝ)) by ring,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ _) (by positivity)

end
end ConformalQFT.Lattice.Mesh.Band
