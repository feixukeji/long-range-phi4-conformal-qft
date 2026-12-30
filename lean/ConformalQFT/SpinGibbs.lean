import ConformalQFT.SpinGraph
import ConformalQFT.SpinUpdate
import ConformalQFT.SpinConditional
import ConformalQFT.SpinStates

/-! Infinite-volume DLR equations in both orders of limits.
For the plus state the external field goes to zero after the volume limit. -/
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction
namespace ConformalQFT.Lattice
open SpinCompact SpinStates
noncomputable section
set_option maxHeartbeats 1400000
variable {π : State} {s g m h C : ℝ}

namespace Spec

lemma first_moment (hb : ExpBound π 1 C) (z : Site) :
    Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ C := by
  have he (σ : Spin) : ‖σ z‖ ≤ Real.exp (1 * |σ z|) := by
    rw [one_mul,Real.norm_eq_abs]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hi := (hb z).1.mono' (measurable_pi_apply z).aestronglyMeasurable (ae_of_all _ he)
  exact ⟨hi,(integral_mono hi.norm (hb z).1 he).trans (hb z).2⟩

lemma limit_identity {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {μ : ι → State} [∀ i, IsProbabilityMeasure (μ i)] {a : ι → ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hC : 0 ≤ C)
    (hb : ∀ᶠ i in l, ExpBound (μ i) 1 C)
    (hw : StateLimit μ l π) (ha : Tendsto a l (𝓝 h)) (m : ℝ)
    (E : Finset Site) (f : Spin →ᵇ ℝ)
    (he : ∀ᶠ i in l, (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m (a i) E σ) ∂μ i) =
      ∫ σ, f σ ∂μ i) :
    (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m h E σ) ∂π) = ∫ σ, f σ ∂π := by
  have := hw.1
  have hb' := limit_exp hw (Eventually.of_forall fun _ => inferInstance) hb
  have ht := expectation_limit hs hg hC (hb.mono fun _ hi => first_moment hi)
    (first_moment hb') hw ha m E f
  exact tendsto_nhds_unique_of_eventuallyEq ht (hw.2 f) he

lemma volume_identity (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hw : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π)
    (E : Finset Site) (f : Spin →ᵇ ℝ) :
    (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m h E σ) ∂π) = ∫ σ, f σ ∂π := by
  obtain ⟨C,hC,hb⟩ := finite_exp hs hg m hh 1
  let μ (n : ℕ) := finiteLaw s g m h (cube n)
  have hp : ∀ n, IsProbabilityMeasure (μ n) := fun n =>
    Griffiths.law_probability hs hg m h (cube n)
  refine limit_identity (μ := μ) (a := fun _ => h) hs hg hC.le
    (Eventually.of_forall fun n => hb (cube n)) hw tendsto_const_nhds m E f ?_
  exact (eventually_subset E).mono fun _ he => finite_conditional hs hg m h he f

lemma gibbs [IsProbabilityMeasure π] (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (ht : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hC : 0 ≤ C) (hb : ExpBound π 1 C)
    (he : ∀ (E : Finset Site) (f : Spin →ᵇ ℝ),
      (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m 0 E σ) ∂π) = ∫ σ, f σ ∂π) :
    Gibbs s g m π := by
  have hi : Integrable (fun σ => σ 0 ^ 2) π := by
    simpa only [monomial,Fin.prod_univ_one] using
      (monomial_bound hb (fun _ : Fin 1 => 0)).2.1
  refine gibbs_of_stationary ht hi fun E => ⟨?_,dlr hs hg m 0 E π (he E)⟩
  filter_upwards [ae_all_iff.mpr (fun x => summable_outside hs hC (first_moment hb) E x)]
    with σ hσ
  exact ⟨fun x _ => hσ x,specification_probability hs hg m 0 E σ⟩

end Spec

theorem Free.gibbs (hp : Free s g m π) (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) :
    Gibbs s g m π := by
  have := hp.1
  obtain ⟨C,hC,hb⟩ := volume_exp hs hg m 1 1
  exact Spec.gibbs hs hg (volume_stationary hs hg le_rfl hp) hC.le (hb 0 (by norm_num) _ hp)
    (Spec.volume_identity hs hg le_rfl hp)

theorem Plus.gibbs (hp : Plus s g m π) (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) :
    Gibbs s g m π := by
  have ht := plus_stationary hs hg hp
  obtain ⟨u,hu,hw⟩ := hp
  have := hw.1
  let P (a : ℝ) := if 0 < a then u a else π
  have hP : ∀ a, IsProbabilityMeasure (P a) := by
    intro a
    unfold P
    split_ifs with ha
    · exact (hu a ha).1
    · exact hw.1
  have he : StateLimit P (𝓝[>] 0) π := by
    refine ⟨hw.1,fun f => (hw.2 f).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [show P a = u a from if_pos ha]
  obtain ⟨C,hC,hb⟩ := volume_exp hs hg m 1 1
  have hb' : ∀ᶠ a in 𝓝[>] (0:ℝ), ExpBound (P a) 1 C := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
    rw [show P a = u a from if_pos ha.1]
    exact hb a ⟨ha.1.le,ha.2⟩ _ (hu a ha.1)
  refine Spec.gibbs hs hg ht hC.le (limit_exp he (Eventually.of_forall hP) hb') fun E f =>
    Spec.limit_identity (a := id) hs hg hC.le hb' he nhdsWithin_le_nhds m E f ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [show P a = u a from if_pos ha]
  exact Spec.volume_identity hs hg (le_of_lt ha) (hu a ha) E f

theorem gibbs_states (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) :
    (∃ π : State, Free s g m π ∧ Gibbs s g m π ∧ PairMoments π) ∧
    ∃ π : State, Plus s g m π ∧ Gibbs s g m π ∧ Integrable (fun σ => σ 0) π := by
  obtain ⟨P,hP⟩ := free_exists hs hg m
  obtain ⟨Q,hQ⟩ := plus_exists hs hg m
  exact ⟨⟨P,hP,hP.gibbs hs hg,free_pairs hs hg hP⟩,⟨Q,hQ,hQ.gibbs hs hg,plus_moment hs hg hQ⟩⟩

end
end ConformalQFT.Lattice
