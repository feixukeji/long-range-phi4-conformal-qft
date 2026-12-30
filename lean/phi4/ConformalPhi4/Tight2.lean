/-
`𝒮'(ℝ^d)` 中的一致紧性：随机分布由一个可测的随机函数给出，且该函数的一阶矩至多多项式增长。
-/
import ConformalPhi4.Tight
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace WeakConv

/-- **一致紧性的判据，积分的形式。** 只要求 `E ∫ |Ψ(y)| (1+‖y‖)^{-q} dy ≤ B`。 -/
theorem tight_of_int {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q] {Φ : Ω → Field E} (hΦ : Measurable Φ) {Ψ : Ω → E → ℝ}
    (hΨm : Measurable (Function.uncurry Ψ)) {DD : 𝓢(E, ℝ) → E → ℝ} {c B q : ℝ} (hc : 0 ≤ c) {m : ℕ}
    (hrep : ∀ ω f, |Φ ω f| ≤ ∫ y, |Ψ ω y| * |DD f y|) (hDD : ∀ f y, |DD f y| ≤ c * P E m f * (1 + ‖y‖) ^ (-q))
    (h1 : ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (|Ψ ω y| * (1 + ‖y‖) ^ (-q))) ∂Q ≤ ENNReal.ofReal B) {N : ℕ} (hN : 0 < N) :
    (Q.map Φ) (KK E m N)ᶜ ≤ ENNReal.ofReal (B * c / N) := by
  have hKm : MeasurableSet (KK E m N) := (KK_compact m N).isClosed.measurableSet
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1y : ∀ y : E, 0 < 1 + ‖y‖ := fun y => by positivity
  have hw : Measurable fun y : E => (1 + ‖y‖) ^ (-q) := (measurable_norm.const_add 1).pow_const _
  set A : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, ENNReal.ofReal (|Ψ ω y| * (1 + ‖y‖) ^ (-q)) with hA
  have hj : Measurable (Function.uncurry fun ω y => ENNReal.ofReal (|Ψ ω y| * (1 + ‖y‖) ^ (-q))) :=
    ((continuous_abs.measurable.comp hΨm).mul (hw.comp measurable_snd)).ennreal_ofReal
  have hAm : Measurable A := hj.lintegral_prod_right'
  -- 坏事件
  have h2 : Φ ⁻¹' (KK E m N)ᶜ ⊆ {ω | ENNReal.ofReal (N / c) ≤ A ω} := by
    intro ω hω
    by_contra hlt
    have hlt' : A ω < ENNReal.ofReal (N / c) := not_le.1 hlt
    refine hω fun f => ?_
    have hi : Integrable fun y => |Ψ ω y| * (1 + ‖y‖) ^ (-q) := by
      refine ⟨((continuous_abs.measurable.comp (hΨm.comp measurable_prodMk_left)).mul hw).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (h1y y) _).le)]
      exact hlt'.trans ENNReal.ofReal_lt_top
    have hc0 : 0 < c := by
      rcases hc.eq_or_lt with h | h
      · rw [← h, div_zero, ENNReal.ofReal_zero] at hlt'; exact absurd hlt' (not_lt.2 bot_le)
      · exact h
    have h3 : ∫ y, |Ψ ω y| * (1 + ‖y‖) ^ (-q) ≤ N / c := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (h1y y) _).le)]
      exact hlt'.le
    have hP : 0 ≤ P E m f := apply_nonneg _ _
    refine (hrep ω f).trans ?_
    calc ∫ y, |Ψ ω y| * |DD f y| ≤ ∫ y, c * P E m f * (|Ψ ω y| * (1 + ‖y‖) ^ (-q)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hi.const_mul _) (ae_of_all _ fun y => ?_)
          calc |Ψ ω y| * |DD f y| ≤ |Ψ ω y| * (c * P E m f * (1 + ‖y‖) ^ (-q)) := mul_le_mul_of_nonneg_left (hDD f y) (abs_nonneg _)
            _ = _ := by ring
      _ = c * P E m f * ∫ y, |Ψ ω y| * (1 + ‖y‖) ^ (-q) := integral_const_mul _ _
      _ ≤ c * P E m f * (N / c) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  rw [Measure.map_apply hΦ hKm.compl]
  rcases hc.eq_or_lt with h | hc0
  · -- `c = 0`：没有坏事件
    have h3 : Φ ⁻¹' (KK E m N)ᶜ = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun f => ?_
      have : ∀ y, DD f y = 0 := fun y => by have := hDD f y; rw [← h, zero_mul, zero_mul] at this; exact abs_nonpos_iff.1 this
      refine (hrep ω f).trans ?_
      simp only [this, mul_zero, integral_zero, abs_zero]
      exact mul_nonneg hN'.le (apply_nonneg _ _)
    rw [h3, measure_empty]; exact bot_le
  refine (measure_mono h2).trans ((meas_ge_le_lintegral_div hAm.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; field_simp

end WeakConv

end ConformalPhi4
