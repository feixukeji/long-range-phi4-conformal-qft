import ConformalQFT.StressDefinitions
import Mathlib.Algebra.Ring.Action.Pointwise.Set
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The translation flux test at two opposite unit displacements. -/

open ConformalPhi4 MeasureTheory Set Filter Topology
open scoped Pointwise

namespace ConformalQFT.Stress

private lemma antipodal_preserves :
    MeasurePreserving (Homeomorph.neg Sphere) (volume : Measure R3).toSphere
      (volume : Measure R3).toSphere := by
  have he (s : Set Sphere) : (Subtype.val : Sphere → R3) '' (Homeomorph.neg Sphere ⁻¹' s) =
      -((Subtype.val : Sphere → R3) '' s) := by
    ext x
    change (∃ u : Sphere, -u ∈ s ∧ u.val = x) ↔ ∃ u : Sphere, u ∈ s ∧ u.val = -x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, hu, rfl⟩
    · rintro ⟨u, hu, hx⟩
      exact ⟨-u, by rwa [neg_neg], by rw [coe_neg_sphere, hx, neg_neg]⟩
  have hm := (Homeomorph.neg Sphere).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, he, Set.smul_neg, Measure.measure_neg]

/-- Both the normal and the mixed tensor change sign under central reflection.
The substitution uses a measure-preserving homeomorphism for arbitrary integrands. -/
private lemma flux_even {T : Mixed}
    (h : ∀ x y, separated x y → ∀ i j, T x y i j + T (-x) (-y) i j = 0)
    {y : R3} (hy : ‖y‖ = 1) (j : Fin 3) :
    flux T 0 y (1/2) j = flux T 0 (-y) (1/2) j := by
  let F (a : R3) (u : Sphere) :=
    ∑ i, u.val i * T (-((1/2 : ℝ) • u.val)) (a - 0 - (1/2 : ℝ) • u.val) i j
  unfold flux
  congr 1
  refine Eq.trans ?_ (antipodal_preserves.integral_comp
    (Homeomorph.neg Sphere).measurableEmbedding (F (-y)))
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  let z := (1/2 : ℝ) • u.val
  have hz : ‖z‖ = 1/2 := by
    have hu : ‖u.val‖ = 1 := by simp
    rw [show z = (1/2 : ℝ) • u.val from rfl, norm_smul_of_nonneg (by norm_num), hu, mul_one]
  have hsep : separated (-z) (y-z) := by
    refine ⟨neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hz]; norm_num)),
      sub_ne_zero.mpr (fun he => ?_), fun he => ?_⟩
    · rw [he, hz] at hy
      norm_num at hy
    · have he' : y = 0 := by rw [← sub_add_cancel y z, ← he, neg_add_cancel]
      rw [he', norm_zero] at hy
      norm_num at hy
  change F y u = F (-y) (-u)
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := h _ _ hsep i j
  simp only [coe_neg_sphere, PiLp.neg_apply, sub_zero, smul_neg]
  rw [show -y - -((1/2 : ℝ) • u.val) = -(y-z) by unfold z; abel]
  change u.val i * T (-z) (y-z) i j = -(u.val i) * T (- -z) (-(y-z)) i j
  rw [eq_neg_of_add_eq_zero_left ht, mul_neg, neg_mul]

/-- On the line through the two insertions, the distance near zero is `1 - a*t`
for either choice of the sign `a`. -/
private lemma axial_derivative {S : Moments} {Δ c : ℝ}
    (hs : ∀ x y : R3, x ≠ y → S 2 ![x,y] = c * ‖x-y‖^(-2*Δ))
    (a : ℝ) (ha : |a| = 1) :
    HasDerivAt (fun t : ℝ => S 2 ![0 + t • axis 0, a • axis 0]) (2*c*Δ*a) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => 1 - a*t) (-a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_sub 1
  have hd := (hlin.rpow_const (p := -2*Δ) (Or.inl (by simp))).const_mul c
  refine (hd.congr_deriv (show _ = 2*c*Δ*a by simp; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hlin.continuousAt.eventually (lt_mem_nhds (show 0 < 1 - a*0 by simp))]
    with t ht
  change 0 < 1 - a*t at ht
  have ha2 : a*a = 1 := by rw [← sq, ← sq_abs, ha, one_pow]
  have he : ‖0 + t • axis 0 - a • axis 0‖ = 1 - a*t := by
    rw [zero_add, ← sub_smul, norm_smul, Real.norm_eq_abs,
      show ‖axis 0‖ = 1 by simp [axis], mul_one]
    have he' : t-a = (1-a*t) * (-a) := by
      linear_combination -t * ha2
    rw [he', abs_mul, abs_of_pos ht, abs_neg, ha, mul_one]
  rw [hs _ _ (sub_ne_zero.mp (norm_ne_zero_iff.mp (he.symm ▸ ht.ne'))), he]

/-- The Ward identity gives opposite nonzero fluxes at the two unit
displacements, contradicting the parity of the mixed three-point function. -/
theorem flux_contradiction {S : Moments} {Δ c : ℝ} (hd : 0 < Δ) (hc : 0 < c)
    (hs : ∀ x y : R3, x ≠ y → S 2 ![x,y] = c * ‖x-y‖^(-2*Δ))
    {T : Mixed} (hw : TranslationWard S T)
    (h : ∀ x y, separated x y → ∀ i j, T x y i j + T (-x) (-y) i j = 0) : False := by
  have haxis : ‖axis 0‖ = 1 := by simp [axis]
  have hw' (a : ℝ) (ha : |a| = 1) :
      -flux T 0 (a • axis 0) (1/2) 0 = 2*c*Δ*a := by
    refine (hw 0 _ (1/2) ?_ 0).unique (axial_derivative hs a ha)
    rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, ha, haxis]
    norm_num
  have hp := hw' 1 (by simp)
  have hm := hw' (-1) (by simp)
  rw [one_smul, flux_even h haxis 0] at hp
  rw [neg_one_smul] at hm
  linarith [mul_pos hc hd]

end ConformalQFT.Stress
