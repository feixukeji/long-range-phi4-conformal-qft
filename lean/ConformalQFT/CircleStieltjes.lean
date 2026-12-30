import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

/-! Stieltjes representation and passage from resolvents to fractional powers. -/

namespace ConformalQFT.Circle

open MeasureTheory
open scoped ComplexConjugate

/-- Use the integral formula for `x^(1-s)` and divide by `x`. The positive
normalization constant is absorbed into the measure, independently of `x`. -/
private lemma stieltjes {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ μ : Measure ℝ, ∀ x : ℝ, 0 < x →
      IntegrableOn (fun r : ℝ => r ^ (-s) * (x + r)⁻¹) (Set.Ioi 0) μ ∧
      x ^ (-s) = ∫ r in Set.Ioi 0, r ^ (-s) * (x + r)⁻¹ ∂μ := by
  have hp : 1 - s ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  refine ⟨μ, fun x hx => ?_⟩
  obtain ⟨hi, he⟩ := hμ x hx.le
  have hexp : 1 - s - 1 = -s := by ring
  have eq : Set.EqOn (fun r => Real.rpowIntegrand₀₁ (1 - s) r x / x)
      (fun r : ℝ => r ^ (-s) * (x + r)⁻¹) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [Real.rpowIntegrand₀₁_eq_pow_div hp (le_of_lt hr) hx.le, hexp, add_comm r x,
      div_right_comm, mul_div_cancel_right₀ _ hx.ne', div_eq_mul_inv]
  refine ⟨IntegrableOn.congr_fun (Integrable.div_const hi x) eq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi eq, integral_div, ← he,
    ← Real.rpow_sub_one hx.ne', hexp]

/-- Transfer positivity of a linear combination of resolvents. Absolute
summability at exponent `s` gives exactly the bound for interchanging the sum
and the Stieltjes integral, even for signed coefficients. -/
theorem stieltjes_nonneg {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    {x c : ℤ → ℝ} (hx : ∀ k, 0 < x k)
    (h : Summable (fun k => (x k) ^ (-s) * c k))
    (hp : ∀ r : ℝ, 0 < r → 0 ≤ ∑' k, (x k + r)⁻¹ * c k) :
    0 ≤ ∑' k, (x k) ^ (-s) * c k := by
  obtain ⟨μ, hμ⟩ := stieltjes hs
  let F (k : ℤ) (r : ℝ) := r ^ (-s) * (x k + r)⁻¹ * c k
  have hi (k : ℤ) : Integrable (F k) (μ.restrict (Set.Ioi 0)) :=
    Integrable.mul_const (hμ _ (hx k)).1 _
  have hn : Summable (fun k => ∫ r in Set.Ioi 0, ‖F k r‖ ∂μ) := by
    refine h.norm.congr fun k => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hx k).le _), (hμ _ (hx k)).2,
      ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    have hpos : 0 ≤ r ^ (-s) * (x k + r)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hr'.le _) (inv_nonneg.mpr (add_pos (hx k) hr').le)
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg hpos]
  have he (k : ℤ) : (x k) ^ (-s) * c k = ∫ r in Set.Ioi 0, F k r ∂μ := by
    rw [(hμ _ (hx k)).2, ← integral_mul_const]
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm hi hn]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  simp only [F, mul_assoc, tsum_mul_left]
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (hp r hr)

end ConformalQFT.Circle
