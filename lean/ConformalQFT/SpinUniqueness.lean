import ConformalQFT.SpinUniquenessEven

/-!
# The two consequences of GPPS used in §4.7

`symmetric_free` identifies the symmetric stationary law by moments.
The proof uses the following steps:

* `Uniqueness.Tangle.plus_gap` bounds the difference of the square densities
  by block fluctuations and a boundary error. The estimate comes from
  switching on finite graphs and counting branches meeting the exterior.
* `Uniqueness.plus_free_square` sends the block size to infinity using
  concentration under both laws. `Uniqueness.free_minimum` supplies the
  lower bound for a stationary Gibbs law.
* `Uniqueness.Replica.even_moment` compares that law to the plus law by
  independently flipping signs in the two half-sum and half-difference
  coordinates. Equality on the diagonal propagates to all even moments.

`unique_of_small_pairs` applies the identification to the symmetrized plus
law. The two-point bound forces zero magnetization, so `Uniqueness.eq_of_zero`
applies to every tempered Gibbs law, with no stationarity assumption.
-/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology SpinCompact

variable {s g m : ℝ} {π : State}

theorem Gibbs.unique_iff_not_magnetized (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Gibbs s g m π) :
    (∀ ρ, Gibbs s g m ρ → ρ = π) ↔ ¬ Magnetized s g m := by
  refine ⟨fun hu hm => ?_,fun hm _ hr => unique_of_not_magnetized hs hg hm hp hr⟩
  obtain ⟨P,Q,hP,hQ,hne⟩ := hm.not_unique (Uniqueness.basic_range hs) hg
  exact hne ((hu P hP).trans (hu Q hQ).symm)

theorem Free.of_not_magnetized (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Gibbs s g m π) (hm : ¬ Magnetized s g m) : Free s g m π := by
  have hs' := Uniqueness.basic_range hs
  obtain ⟨P,hP⟩ := free_exists hs' hg m
  exact unique_of_not_magnetized hs hg hm hp (hP.gibbs hs' hg) ▸ hP

theorem Plus.symm_small_pairs_iff (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hπ : Plus s g m π) :
    (∀ D : Finset Site, ∀ c > (0:ℝ), ∃ z ∉ D, pair (Uniqueness.symmLaw π) z < c) ↔
      (∀ D : Finset Site, ∀ c > (0:ℝ), ∃ z ∉ D, pair π z < c) := by
  have he := (Uniqueness.plus_symm (Uniqueness.basic_range hs) hg hπ).2.2.2.2
  simp_rw [fun z => (he z).1]

theorem Plus.unique_of_small_pairs (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hπ : Plus s g m π)
    (hp : ∀ D : Finset Site, ∀ c > (0:ℝ), ∃ z ∉ D, pair π z < c) :
    ∀ ρ, Gibbs s g m ρ → ρ = π := by
  have hs' := Uniqueness.basic_range hs
  have hz : (∫ σ, σ 0 ∂π) = 0 := by
    by_contra h
    obtain ⟨z,_,hz⟩ := hp ∅ _ (sq_pos_of_ne_zero h)
    exact hz.not_ge (Uniqueness.plus_pair hs' hg hπ z)
  exact fun _ hr => Uniqueness.eq_of_zero hs hg hπ hz hr

namespace Uniqueness

lemma free_reversal (s g m : ℝ) (hp : Free s g m π) :
    MeasurePreserving Neg.neg π π := by
  have := hp.1
  have hm : Measurable (Neg.neg : Spin → Spin) := measurable_neg
  have := Measure.isProbabilityMeasure_map (μ := π) hm.aemeasurable
  refine ⟨hm,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  let F := f.compContinuous ⟨Neg.neg,continuous_neg⟩
  refine tendsto_nhds_unique (hp.2 F) ((hp.2 f).congr fun n => ?_)
  let E := cube n
  have hr (t : Griffiths.Space E) : replace E 0 (-t) = -replace E 0 t := by
    funext z
    by_cases hz : z ∈ E <;> simp [replace,hz]
  have he := negate s g m (0 : Griffiths.Space E) (fun t => f (replace E 0 t))
  simp only [neg_zero,hr] at he
  change (∫ σ, f σ ∂finiteLaw s g m 0 E) = ∫ σ, F σ ∂finiteLaw s g m 0 E
  rw [← zero_law,integral_map (Griffiths.replace_measurable _).aemeasurable
    f.continuous.aestronglyMeasurable,integral_map (Griffiths.replace_measurable _).aemeasurable
    F.continuous.aestronglyMeasurable]
  exact he

lemma range_one (hs : s ∈ Ioc (3/4:ℝ) (4/5)) : s ∈ Ioo (3/4:ℝ) 1 :=
  ⟨hs.1,by linarith [hs.2]⟩

end Uniqueness

open Uniqueness

/-- Every translation-invariant spin-reversal-symmetric Gibbs law with
single-site exponential moments is the free-boundary thermodynamic limit. -/
theorem symmetric_free {s g m : ℝ} {π : State}
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hg : 0 < g) (hπ : Gibbs s g m π)
    (ht : ∀ a, MeasurePreserving (SpinTemper.shift a) π π)
    (hf : MeasurePreserving Neg.neg π π)
    (he : ∀ b, ∃ C > (0:ℝ), ExpBound π b C) : Free s g m π := by
  have hs' := range_one hs
  have hs0 := basic_range hs'
  obtain ⟨P,hP⟩ := free_exists hs0 hg m
  obtain ⟨Q,hQ⟩ := plus_exists hs0 hg m
  have := hπ.1
  have := hP.1
  have hI : AllInt π := exp_all (he 1).choose_spec.2
  have hJ := volume_all hs0 hg le_rfl hP
  have heq : π = P := by
    refine state_moments_ext ?_ fun n x => ?_
    · intro μ hμ b z
      rcases mem_insert_iff.mp hμ with rfl|hμ
      · exact ((he b).choose_spec.2 z).1
      rw [mem_singleton_iff.mp hμ]
      obtain ⟨_,_,hb⟩ := SpinStates.volume_exp hs0 hg m 0 b
      exact (hb 0 ⟨le_rfl,le_rfl⟩ P hP z).1
    · rcases Nat.even_or_odd n with hn|hn
      · exact (Replica.even_moment hs' hg hQ hπ hI ht hn x).symm.trans
          (Replica.even_moment hs' hg hQ (hP.gibbs hs0 hg) hJ
            (volume_stationary hs0 hg le_rfl hP) hn x)
      exact (Replica.odd_moment hf hn x).trans
        (Replica.odd_moment (free_reversal _ _ _ hP) hn x).symm
  exact heq.symm ▸ hP

/-- Arbitrarily small free two-point functions exclude spontaneous
magnetization. Uniqueness then holds without any symmetry or additional
moment hypotheses on the competing tempered Gibbs law. -/
theorem unique_of_small_pairs {s g m : ℝ} {π : State}
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hg : 0 < g) (hπ : Free s g m π)
    (hp : ∀ D : Finset Site, ∀ c > (0:ℝ), ∃ z ∉ D, pair π z < c) :
    ∀ ρ, Gibbs s g m ρ → ρ = π := by
  have hs' := range_one hs
  have hs0 := basic_range hs'
  obtain ⟨P,hP⟩ := plus_exists hs0 hg m
  obtain ⟨hr,ht,hf,he,hpair⟩ := plus_symm hs0 hg hP
  have heq := hπ.unique (symmetric_free hs hg hr ht hf he)
  have hz : (∫ σ, σ 0 ∂P) = 0 := by
    by_contra hn
    obtain ⟨z,_,hz⟩ := hp ∅ _ (sq_pos_of_ne_zero hn)
    rw [heq] at hz
    exact hz.not_ge (hpair z).2
  exact fun _ hρ => (eq_of_zero hs' hg hP hz hρ).trans
    (eq_of_zero hs' hg hP hz (hπ.gibbs hs0 hg)).symm

end ConformalQFT.Lattice
