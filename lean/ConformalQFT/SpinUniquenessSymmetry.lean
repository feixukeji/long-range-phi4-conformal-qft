import ConformalQFT.SpinUniquenessZero

/-! Averaging a Gibbs law with its spin reversal. In particular the
symmetrized plus state retains the positive lower bound for all pairs. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology SpinCompact
open scoped BoundedContinuousFunction ENNReal
namespace Uniqueness
open SpinTemper SpinConditional Spec
noncomputable section
set_option maxHeartbeats 1200000

variable {s g m : ℝ} {π : State}

def symmLaw (π : State) : State := (2 : ℝ≥0∞)⁻¹ • (π + π.map Neg.neg)

lemma symm_probability [IsProbabilityMeasure π] : IsProbabilityMeasure (symmLaw π) := by
  have := Measure.isProbabilityMeasure_map (μ := π) (measurable_neg (G := Spin)).aemeasurable
  constructor
  rw [symmLaw,Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,
    smul_eq_mul,one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

lemma symm_neg (π : State) : MeasurePreserving Neg.neg (symmLaw π) (symmLaw π) := by
  refine ⟨measurable_neg,?_⟩
  rw [symmLaw,Measure.map_smul,Measure.map_add _ _ measurable_neg,
    Measure.map_map measurable_neg measurable_neg,neg_comp_neg,Measure.map_id,add_comm]

lemma symm_stationary (ht : ∀ a, MeasurePreserving (shift a) π π) :
    ∀ a, MeasurePreserving (shift a) (symmLaw π) (symmLaw π) := by
  intro a
  have hm := (ht a).measurable
  refine ⟨hm,?_⟩
  rw [symmLaw, Measure.map_smul,Measure.map_add _ _ hm,Measure.map_map hm measurable_neg,
    show shift a ∘ Neg.neg = Neg.neg ∘ shift a from rfl,
    ← Measure.map_map measurable_neg hm,(ht a).map_eq]

lemma symm_integral {F : Spin → ℝ} (hm : Measurable F) (hi : Integrable F π)
    (hj : Integrable (fun σ => F (-σ)) π) :
    Integrable F (symmLaw π) ∧
      (∫ σ, F σ ∂symmLaw π) = ((∫ σ, F σ ∂π) + ∫ σ, F (-σ) ∂π) / 2 := by
  have hn : Integrable F (π.map Neg.neg) :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable).mpr hj
  unfold symmLaw
  refine ⟨(hi.add_measure hn).smul_measure (by simp),?_⟩
  rw [integral_smul_measure,integral_add_measure hi hn,
    integral_map measurable_neg.aemeasurable hm.aestronglyMeasurable]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

lemma symm_even {F : Spin → ℝ} (hm : Measurable F) (hi : Integrable F π)
    (hf : ∀ σ, F (-σ) = F σ) :
    Integrable F (symmLaw π) ∧ (∫ σ, F σ ∂symmLaw π) = ∫ σ, F σ ∂π := by
  have h := symm_integral hm hi (by simpa only [hf] using hi)
  simp only [hf] at h
  exact ⟨h.1,by linarith [h.2]⟩

lemma symm_exp {b C : ℝ} (h : ExpBound π b C) : ExpBound (symmLaw π) b C := by
  intro x
  obtain ⟨hi,he⟩ := symm_even (F := fun σ : Spin => Real.exp (b * |σ x|))
    (measurable_const.mul (measurable_pi_apply x).abs).exp (h x).1 (fun _ => by simp)
  exact ⟨hi,he.trans_le (h x).2⟩

lemma reverse_update (s g m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ) (σ : Spin) :
    update s g m 0 E f (-σ) =
      update s g m 0 E (f.compContinuous ⟨Neg.neg,continuous_neg⟩) σ := by
  have he : field s 0 E (-σ) = -field s 0 E σ := by
    funext i
    rw [field, Pi.neg_apply,field,zero_add,zero_add,← tsum_neg]
    exact tsum_congr fun y => by by_cases hy : y ∈ E <;> simp [outside,hy]
  have hr (t : Griffiths.Space E) : replace E (-σ) (-t) = -replace E σ t := by
    funext x
    by_cases hx : x ∈ E <;> simp [replace,hx]
  rw [update,update,as_law,as_law,he,negate]
  simp_rw [hr]
  rfl

theorem symm_gibbs (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    (ht : ∀ a, MeasurePreserving (shift a) π π)
    (he : ∀ b, ∃ C > (0:ℝ), ExpBound π b C) : Gibbs s g m (symmLaw π) := by
  have := hp.1
  have : IsProbabilityMeasure (symmLaw π) := symm_probability
  obtain ⟨C,hC,hb⟩ := he 1
  refine Spec.gibbs hs hg (symm_stationary ht) hC.le (symm_exp hb) fun E f => ?_
  let f' := f.compContinuous ⟨Neg.neg,continuous_neg⟩
  have hi (F : Spin →ᵇ ℝ) : Integrable (update s g m 0 E F) π := by
    refine Integrable.of_bound (specification_measurable s g m 0 E F).aestronglyMeasurable
      ‖F‖ (ae_of_all _ fun σ => ?_)
    rw [update,as_law]
    exact Spec.bound hs hg m E F (σ,field s 0 E σ)
  have hj : Integrable (fun σ => update s g m 0 E f (-σ)) π := by
    simp_rw [reverse_update]
    exact hi f'
  change (∫ σ, update s g m 0 E f σ ∂symmLaw π) = _
  rw [(symm_integral (F := update s g m 0 E f) (specification_measurable s g m 0 E f) (hi f) hj).2,
    (symm_integral f.continuous.measurable (f.integrable π) (f'.integrable π)).2]
  simp_rw [reverse_update,dlr_integral hs hg hp]
  rfl

theorem plus_symm (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) :
    Gibbs s g m (symmLaw π) ∧
    (∀ a, MeasurePreserving (shift a) (symmLaw π) (symmLaw π)) ∧
    MeasurePreserving Neg.neg (symmLaw π) (symmLaw π) ∧
    (∀ b, ∃ C > (0:ℝ), ExpBound (symmLaw π) b C) ∧
    (∀ z, pair (symmLaw π) z = pair π z ∧ (∫ σ, σ 0 ∂π)^2 ≤ pair (symmLaw π) z) := by
  have ht : ∀ a, MeasurePreserving (shift a) π π := plus_stationary hs hg hp
  have he := plus_exp hs hg hp
  refine ⟨symm_gibbs hs hg (hp.gibbs hs hg) ht he, symm_stationary ht,symm_neg π,?_,?_⟩
  · intro b
    obtain ⟨C,hC,hb⟩ := he b
    exact ⟨C,hC,symm_exp hb⟩
  intro z
  have := hp.choose_spec.2.1
  obtain ⟨C,_,hb⟩ := he 1
  have hi : Integrable (fun σ => σ 0 * σ z) π := by
    simpa only [show monomial ![(0:Site),z] = (fun σ => σ 0 * σ z) by
      funext σ; simp [monomial, Fin.prod_univ_two]] using
      monomial_integrable (fun x => (hb x).1) ![0,z]
  have h : pair (symmLaw π) z = pair π z := (symm_even
    ((measurable_pi_apply 0).mul (measurable_pi_apply z)) hi (fun _ => by simp)).2
  exact ⟨h,(plus_pair hs hg hp z).trans_eq h.symm⟩

end
end Uniqueness
end ConformalQFT.Lattice
