import ConformalQFT.SpinField
import ConformalQFT.SpinTransfer
import ConformalQFT.SpinScalingTight
import ConformalPhi4.Determined
import ConformalPhi4.WeakConv

/-! Scaling through all positive real scales. A compact-test characteristic
functional identifies every cluster point of the tight family. -/

open MeasureTheory ConformalPhi4 Filter Topology
namespace ConformalQFT.Lattice
namespace SpinScaling

private lemma weak_of_tail {μ : ℝ → Law} [∀ Λ, IsProbabilityMeasure (μ Λ)]
    {ν : Law} [IsProbabilityMeasure ν] {R : ℝ} (ht : IsTightMeasureSet (μ '' Set.Ici R))
    (hc : ∀ f : Test, HasCompactSupport f →
      Tendsto (fun Λ => ∫ φ, phase (φ f) ∂μ Λ) atTop (𝓝 (∫ φ, phase (φ f) ∂ν))) :
    WeakLim μ atTop ν := by
  let p : ℝ → ProbabilityMeasure Config := fun Λ => ⟨μ Λ,inferInstance⟩
  let q : ProbabilityMeasure Config := ⟨ν,inferInstance⟩
  have hk : IsCompact (closure (p '' Set.Ici R)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine ht.subset ?_
    rintro _ ⟨_,⟨Λ,hΛ,rfl⟩,rfl⟩
    exact ⟨Λ,hΛ,rfl⟩
  have hm : ∀ᶠ Λ in atTop, p Λ ∈ closure (p '' Set.Ici R) :=
    (eventually_ge_atTop R).mono fun Λ hΛ => subset_closure ⟨Λ,hΛ,rfl⟩
  have hw : Tendsto p atTop (𝓝 q) := by
    refine hk.tendsto_nhds_of_unique_mapClusterPt hm fun v _ hv => ?_
    obtain ⟨u,hu,hv⟩ := mapClusterPt_iff_ultrafilter.mp hv
    have : IsProbabilityMeasure v.val := v.property
    refine Subtype.ext (Determined.ext_charFun_cs (ν := v.val) (ν' := ν) fun f hf => ?_)
    exact tendsto_nhds_unique (((WeakConv.char_meas_cont f).tendsto v).comp hv)
      ((hc f hf).mono_left hu)
  exact fun G => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw G

end SpinScaling

/-- A stationary tempered lattice state with nonnegative two-point function
converges as a random distribution once the indicated compact tests converge. -/
theorem scaling_of_tests {Δ : ℝ} {π : State} [IsProbabilityMeasure π] {ν : Law}
    [IsProbabilityMeasure ν]
    (ht : Tempered π) (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π)
    (h₂ : ∀ f : Test, HasCompactSupport f → Tendsto (fun Λ => ∫ σ, (sampled Δ Λ f σ)^2 ∂π)
      atTop (𝓝 (∫ φ, (φ f)^2 ∂ν)))
    (hc : ∀ f : Test, HasCompactSupport f → Tendsto (fun Λ => ∫ σ, phase (sampled Δ Λ f σ) ∂π)
      atTop (𝓝 (∫ φ, phase (φ f) ∂ν))) : ScalingLimit Δ π ν := by
  refine ⟨SpinField.value Δ, fun Λ hΛ => ⟨SpinField.measurable Δ Λ,
    ht.2.mono fun _ hσ f => SpinField.hasSum Δ hΛ hσ f⟩, ?_⟩
  have : ∀ Λ, IsProbabilityMeasure (π.map (SpinField.value Δ Λ)) :=
    fun Λ => Measure.isProbabilityMeasure_map (SpinField.measurable Δ Λ).aemeasurable
  obtain ⟨R,hR⟩ := SpinScaling.tight ht hs hp h₂
  refine SpinScaling.weak_of_tail hR fun f hf => (hc f hf).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Λ hΛ
  have hm : Continuous (fun φ : Config => phase (φ f)) :=
    (show Continuous phase by unfold phase; fun_prop).comp (FieldBorel.cont_ev f)
  rw [integral_map (SpinField.measurable Δ Λ).aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (ht.2.mono fun σ hσ => congrArg phase (SpinField.hasSum Δ hΛ hσ f).tsum_eq)

end ConformalQFT.Lattice
