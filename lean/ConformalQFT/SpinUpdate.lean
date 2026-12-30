import ConformalQFT.SpinSpecification
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The conditional resampling law on the full spin space. Equality on
bounded continuous tests implies the conditional equations for all events. -/
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ProbabilityTheory
namespace ConformalQFT.Lattice.Spec
open Griffiths
noncomputable section
set_option maxHeartbeats 1200000

def resample (s g m h : ℝ) (E : Finset Site) : ProbabilityTheory.Kernel Spin (Space E) where
  toFun := specification s g m h E
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [as_law,law,tilted_apply_eq_ofReal_integral' _ hA,integral_div]
    have hm : Measurable (fun p : Spin × Space E =>
        Real.exp (exponent s g m (field s h E p.1) p.2)) :=
      ((exponent_continuous s g m).measurable.comp
        (((measurable_field s h E).comp measurable_fst).prodMk measurable_snd)).exp
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A) |>.measurable.div
      (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).ennreal_ofReal

theorem dlr {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (E : Finset Site) (π : State) [IsProbabilityMeasure π]
    (he : ∀ f : Spin →ᵇ ℝ, (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m h E σ) ∂π) =
      ∫ σ, f σ ∂π) :
    ∀ A : Set Spin, MeasurableSet A →
      let p := fun σ => specification s g m h E σ (replace E σ ⁻¹' A)
      AEMeasurable p π ∧ π A = ∫⁻ σ, p σ ∂π := by
  let K := resample s g m h E
  have : ProbabilityTheory.IsMarkovKernel K := ⟨specification_probability hs hg m h E⟩
  let R := Function.uncurry (replace E)
  have hm : Measurable R := (replace_continuous E).measurable
  have := Measure.isProbabilityMeasure_map (μ := π ⊗ₘ K) hm.aemeasurable
  have hp : π = (π ⊗ₘ K).map R := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
      Measure.integral_compProd]
    · exact (he f).symm
    · exact Integrable.of_bound (f.continuous.measurable.comp hm).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  intro A hA p
  have hB : MeasurableSet (R ⁻¹' A) := hm hA
  refine ⟨(ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := K) hB).aemeasurable,?_⟩
  exact (congrArg (fun μ : State => μ A) hp).trans
    ((Measure.map_apply hm hA).trans (Measure.compProd_apply hB))

end
end ConformalQFT.Lattice.Spec
