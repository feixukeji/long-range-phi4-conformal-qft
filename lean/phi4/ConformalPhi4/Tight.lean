/-
`𝒮'(ℝ^d)` 中的一致紧性：随机分布由一个可测的随机函数给出，且该函数的一阶矩至多多项式增长。
-/
import ConformalPhi4.WeakConv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace WeakConv

/-- 权 `(1 + ‖y‖)^{-r}` 的积分。 -/
noncomputable def Iw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (r : ℝ) : ℝ := ∫ y : E, (1 + ‖y‖) ^ (-r)

lemma Iw_nonneg (r : ℝ) : 0 ≤ Iw E r := integral_nonneg fun _ => by positivity

/-- **一致紧性的判据。** 随机分布满足 `|Φ(f)| ≤ ∫ |Ψ(y)| |(𝒟 f)(y)| dy`，`E|Ψ(y)| ≤ B (1+‖y‖)^p`，
`|𝒟 f(y)| ≤ c P_m(f) (1+‖y‖)^{-q}`，`q - p > d`，则 `P(Φ ∉ K_{m,N}) ≤ B c I / N`。 -/
theorem tight_of_rep {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q] {Φ : Ω → Field E} (hΦ : Measurable Φ) {Ψ : Ω → E → ℝ}
    (hΨm : Measurable (Function.uncurry Ψ)) {DD : 𝓢(E, ℝ) → E → ℝ} {c B p q : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) {m : ℕ} (hpq : (Module.finrank ℝ E : ℝ) < q - p)
    (hrep : ∀ ω f, |Φ ω f| ≤ ∫ y, |Ψ ω y| * |DD f y|) (hDD : ∀ f y, |DD f y| ≤ c * P E m f * (1 + ‖y‖) ^ (-q))
    (hΨ : ∀ y, ∫⁻ ω, ENNReal.ofReal |Ψ ω y| ∂Q ≤ ENNReal.ofReal (B * (1 + ‖y‖) ^ p)) {N : ℕ} (hN : 0 < N) :
    (Q.map Φ) (KK E m N)ᶜ ≤ ENNReal.ofReal (B * c * Iw E (q - p) / N) := by
  have hKm : MeasurableSet (KK E m N) := (KK_compact m N).isClosed.measurableSet
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1y : ∀ y : E, 0 < 1 + ‖y‖ := fun y => by positivity
  have hw : Measurable fun y : E => (1 + ‖y‖) ^ (-q) := (measurable_norm.const_add 1).pow_const _
  set A : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, ENNReal.ofReal (|Ψ ω y| * (1 + ‖y‖) ^ (-q)) with hA
  have hj : Measurable (Function.uncurry fun ω y => ENNReal.ofReal (|Ψ ω y| * (1 + ‖y‖) ^ (-q))) :=
    ((continuous_abs.measurable.comp hΨm).mul (hw.comp measurable_snd)).ennreal_ofReal
  have hAm : Measurable A := hj.lintegral_prod_right'
  -- `E A ≤ B I`
  have h1 : ∫⁻ ω, A ω ∂Q ≤ ENNReal.ofReal (B * Iw E (q - p)) := by
    rw [hA, lintegral_lintegral_swap hj.aemeasurable]
    have h2 : ∀ y : E, ∫⁻ ω, ENNReal.ofReal (|Ψ ω y| * (1 + ‖y‖) ^ (-q)) ∂Q ≤ ENNReal.ofReal (B * (1 + ‖y‖) ^ (-(q - p))) := fun y => by
      have m1 : Measurable fun ω => ENNReal.ofReal |Ψ ω y| := (continuous_abs.measurable.comp (hΨm.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
      have h0 : 0 ≤ (1 + ‖y‖) ^ (-q) := (Real.rpow_pos_of_pos (h1y y) _).le
      calc _ = ∫⁻ ω, ENNReal.ofReal |Ψ ω y| * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) ∂Q := lintegral_congr fun ω => ENNReal.ofReal_mul (abs_nonneg _)
        _ = (∫⁻ ω, ENNReal.ofReal |Ψ ω y| ∂Q) * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) := lintegral_mul_const _ m1
        _ ≤ ENNReal.ofReal (B * (1 + ‖y‖) ^ p) * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) := mul_le_mul_left (hΨ y) _
        _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hB (Real.rpow_pos_of_pos (h1y y) _).le), mul_assoc, ← Real.rpow_add (h1y y)]
            congr 3; ring
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    rw [Iw, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((integrable_one_add_norm hpq).const_mul _) (ae_of_all _ fun y => mul_nonneg hB (Real.rpow_pos_of_pos (h1y y) _).le)]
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

/-- 点值的衰减。 -/
lemma P_decay (m : ℕ) (f : 𝓢(E, ℝ)) (y : E) : |f y| ≤ 2 ^ m * P E m f * (1 + ‖y‖) ^ (-(m : ℝ)) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) (k := m) (n := 0) le_rfl le_rfl f y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have h1 : (Finset.Iic (m, 0)).sup (fun q : ℕ × ℕ => SchwartzMap.seminorm ℝ q.1 q.2) f ≤ P E m f := by
    refine Seminorm.le_def.1 (Finset.sup_mono (f := schwartzSeminormFamily ℝ E ℝ) fun q hq => ?_) f
    obtain ⟨h2, h3⟩ := Prod.le_def.1 (Finset.mem_Iic.1 hq)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    simp only at h2 h3; omega
  have h0 : 0 < (1 + ‖y‖) ^ m := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h0, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end WeakConv

end ConformalPhi4
