import ConformalQFT.LatticeDefinitions
import ConformalQFT.SpinCompactExt
import ConformalQFT.SpinCompactTight

/-! A moment criterion for weak convergence of lattice spin states. -/

open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice
open SpinCompact

/-- Uniform single-site exponential bounds and convergence of all mixed moments
give a unique weak limit. Each exponential bound is only required eventually,
and the filter need not be countably generated. -/
theorem state_of_moments {ι : Type} {l : Filter ι} [l.NeBot] (μ : ι → State)
    (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (he : ∀ b : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in l, ∀ x : Site,
      Integrable (fun σ => Real.exp (b * |σ x|)) (μ i) ∧
      (∫ σ, Real.exp (b * |σ x|) ∂μ i) ≤ C)
    (hm : ∀ n : ℕ, ∀ x : Fin n → Site, ∃ m : ℝ,
      Tendsto (fun i => ∫ σ, ∏ j, σ (x j) ∂μ i) l (𝓝 m)) :
    ∃ π : State, StateLimit μ l π ∧
      (∀ b : ℝ, ∃ C > (0:ℝ), ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) π ∧
        (∫ σ, Real.exp (b * |σ x|) ∂π) ≤ C) ∧
      ∀ n : ℕ, ∀ x : Fin n → Site, Integrable (fun σ => ∏ j, σ (x j)) π ∧
        Tendsto (fun i => ∫ σ, ∏ j, σ (x j) ∂μ i) l (𝓝 (∫ σ, ∏ j, σ (x j) ∂π)) := by
  obtain ⟨C,hC,h₁⟩ := he 1
  have hc := compact_family hC
  have hmem : ∀ᶠ i in l, prob μ i ∈ closure {P : ProbabilityMeasure Spin |
      ExpBound (P : State) 1 C} := by
    filter_upwards [prob_eq hp, h₁] with i hi hi'
    apply subset_closure
    change ExpBound (prob μ i : State) 1 C
    rwa [hi]
  have identify (P : ProbabilityMeasure Spin) (hP : MapClusterPt P l (prob μ)) :
      (∀ b : ℝ, ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) (P : State)) ∧
      ∀ n : ℕ, ∀ x : Fin n → Site,
        Tendsto (fun i => ∫ σ, ∏ j, σ (x j) ∂μ i) l
          (𝓝 (∫ σ, ∏ j, σ (x j) ∂(P : State))) := by
    obtain ⟨u,hu,ht⟩ := mapClusterPt_iff_ultrafilter.mp hP
    have hpu := hp.filter_mono hu
    have hw := state_limit hpu ht
    constructor
    · intro b x
      obtain ⟨B,_,hb⟩ := he b
      exact (limit_exp hw hpu (b := b) (C := B) (hb.filter_mono hu) x).1
    · intro n x
      obtain ⟨m,htm⟩ := hm n x
      have hlim := (limit_monomial hw hpu (C := C) (h₁.filter_mono hu) x).2
      have heq := tendsto_nhds_unique (htm.mono_left hu) hlim
      exact heq ▸ htm
  obtain ⟨P,_,hP⟩ := hc.exists_mapClusterPt_of_frequently hmem.frequently
  have hπ := identify P hP
  have ht : Tendsto (prob μ) l (𝓝 P) := by
    refine hc.tendsto_nhds_of_unique_mapClusterPt hmem fun Q _ hQ => ?_
    have hq := identify Q hQ
    refine Subtype.ext (state_moments_ext (π := (Q : State)) (π' := (P : State)) ?_ ?_)
    · intro R hR
      rcases mem_insert_iff.mp hR with rfl | hR
      · exact hq.1
      · rw [mem_singleton_iff.mp hR]
        exact hπ.1
    · exact fun n x => tendsto_nhds_unique (hq.2 n x) (hπ.2 n x)
  have hw := state_limit hp ht
  refine ⟨P, hw, ?_, fun _ x => limit_monomial hw hp (C := C) h₁ x⟩
  intro b
  obtain ⟨B,hB,hb⟩ := he b
  exact ⟨B,hB,limit_exp hw hp (b := b) (C := B) hb⟩

end ConformalQFT.Lattice
