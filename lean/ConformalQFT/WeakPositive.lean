import ConformalQFT.Schur
import ConformalQFT.Density
import ConformalQFT.LatticeDefinitions

/-! A bounded continuous reflection test passes to a weak limit of
probability measures. Both its real and its imaginary parts are tested. -/
open MeasureTheory Set Filter Topology
open scoped ComplexOrder ComplexConjugate BoundedContinuousFunction
namespace ConformalQFT
open ConformalPhi4

lemma weak_positive {ι X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} [l.NeBot] {μ : ι → Measure X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)))
    (F : X → ℂ) (hc : Continuous F) {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C)
    (h : ∀ᶠ i in l, 0 ≤ ∫ x, F x ∂μ i) : 0 ≤ ∫ x, F x ∂ν := by
  let A := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (F x).re)
    (Complex.continuous_re.comp hc) C (fun x => (Complex.abs_re_le_norm _).trans (hb x))
  let B := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (F x).im)
    (Complex.continuous_im.comp hc) C (fun x => (Complex.abs_im_le_norm _).trans (hb x))
  have he (π : Measure X) [IsProbabilityMeasure π] :
      (∫ x, F x ∂π).re = ∫ x, A x ∂π ∧ (∫ x, F x ∂π).im = ∫ x, B x ∂π := by
    have hi : Integrable F π :=
      Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hb)
    exact ⟨(integral_re hi).symm,(integral_im hi).symm⟩
  rw [Complex.nonneg_iff,(he ν).1,(he ν).2]
  constructor
  · refine ge_of_tendsto (hw A) ?_
    filter_upwards [hp,h] with i hi hi'
    rw [← (he _).1]
    exact (Complex.nonneg_iff.mp hi').1
  · refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hw B) ?_
    filter_upwards [hp,h] with i hi hi'
    rw [← (he _).2]
    exact (Complex.nonneg_iff.mp hi').2

namespace Lattice

def OnPositive (F : Spin → ℂ) : Prop :=
  ∀ σ τ : Spin, (∀ z : Site, 0 < z 0 → σ z = τ z) → F σ = F τ

def SpinPositive (R : Site → Site) (π : State) : Prop :=
  ∀ F : Spin → ℂ, Continuous F → OnPositive F → ∀ C : ℝ, (∀ σ, ‖F σ‖ ≤ C) →
    0 ≤ ∫ σ, conj (F (σ ∘ R)) * F σ ∂π

theorem StateLimit.positive {ι : Type} {l : Filter ι} [l.NeBot]
    {μ : ι → State} {π : State} (hw : StateLimit μ l π) {R : Site → Site}
    (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) (hr : ∀ᶠ i in l, SpinPositive R (μ i)) :
    SpinPositive R π := by
  have := hw.1
  intro F hf ho C hb
  have hR : Continuous (fun σ : Spin => σ ∘ R) := continuous_pi fun _ => continuous_apply _
  refine weak_positive hp hw.2 _ ((Complex.continuous_conj.comp (hf.comp hR)).mul hf) (C := C*C) ?_
    (hr.mono fun _ hi => hi F hf ho C hb)
  intro σ
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb σ))

end Lattice
end ConformalQFT
