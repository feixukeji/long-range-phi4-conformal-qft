import ConformalQFT.ProcessLaws
import ConformalQFT.ProcessMoments
import ConformalQFT.ContinuousField

/-! Existence of the continuous Gaussian field from a power bound on its increments. -/

open ConformalPhi4 MeasureTheory Matrix
open scoped ComplexOrder

namespace ConformalQFT

/-- A continuous version is measurable up to a null set in the compact-open
Borel structure: its values on a countable dense set determine the path. -/
private lemma Process.aemeasurable_version {μ : Measure (R3 → ℝ)}
    {F : (R3 → ℝ) → ContinuousMap R3 ℝ} (hF : ∀ x, ∀ᵐ f ∂μ, F f x = f x) :
    AEMeasurable F μ := by
  let d := TopologicalSpace.denseSeq R3
  let E : ContinuousMap R3 ℝ → ℕ → ℝ := fun g n => g (d n)
  have hc : Continuous E := continuous_pi fun n => continuous_eval_const (d n)
  have he : Function.Injective E := by
    intro f g h
    exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq R3).equalizer
      f.continuous g.continuous h)
  refine (hc.measurableEmbedding he).aemeasurable_comp_iff.mp ?_
  exact aemeasurable_pi_lambda _ fun n =>
    (measurable_pi_apply (d n)).aemeasurable.congr ((hF (d n)).mono fun _ h => h.symm)

/-- A stationary positive semidefinite kernel with power-bounded variance of
increments admits a centered Gaussian probability law on continuous functions. -/
theorem continuous_gaussian {K : R3 → ℝ}
    (hp : ∀ (n : ℕ) (x : Fin n → R3), (Matrix.of fun i j => (K (x i - x j) : ℂ)).PosSemidef)
    {C α : ℝ} (hc : 0 < C) (ha : 0 < α) (hb : ∀ x : R3, K 0 - K x ≤ C * ‖x‖^α) :
    ∃ μ : Measure (ContinuousMap R3 ℝ), IsProbabilityMeasure μ ∧
    ∀ (n : ℕ) (x : Fin n → R3) (a : Fin n → ℝ),
      (∫ φ, Complex.exp (((∑ i, a i * φ (x i) : ℝ) : ℂ) * Complex.I) ∂μ) =
        Complex.exp (-((∑ i, ∑ j, a i * a j * K (x i - x j) : ℝ) : ℂ) / 2) := by
  obtain ⟨μ, hμ, hinc, hchar⟩ := Process.exists_gaussian_process hp
  obtain ⟨F, hF⟩ := Process.continuous_modification hinc hc ha hb
  have hm := Process.aemeasurable_version hF
  refine ⟨μ.map F, Measure.isProbabilityMeasure_map hm, fun n x a => ?_⟩
  have hsum : Continuous (fun φ : ContinuousMap R3 ℝ => ∑ i, a i * φ (x i)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const _)
  have hmeas : Continuous fun φ : ContinuousMap R3 ℝ =>
      Complex.exp (((∑ i, a i * φ (x i) : ℝ) : ℂ) * Complex.I) :=
    ((Complex.continuous_ofReal.comp hsum).mul continuous_const).cexp
  rw [integral_map hm hmeas.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) (hchar n x a)
  filter_upwards [ae_all_iff.mpr fun i => hF (x i)] with f hf
  simp only [hf]

end ConformalQFT
