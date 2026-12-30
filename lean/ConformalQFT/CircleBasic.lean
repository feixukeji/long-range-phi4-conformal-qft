import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Time frequencies and absolute convergence of the covariance on a circle. -/

namespace ConformalQFT.Circle

open MeasureTheory
open scoped ComplexConjugate

noncomputable def freq (T : ℝ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / T

noncomputable def kernel (s T b t : ℝ) : ℝ :=
  T⁻¹ * ∑' k : ℤ, ((freq T k)^2 + b)^(-s) * Real.cos (freq T k * t)

/-- The same comparison also covers the ordinary resolvent (`s = 1`). -/
theorem summable_of_half_lt {s T b : ℝ} (hs : 1/2 < s) (hT : 0 < T) (hb : 0 < b) :
    Summable (fun k : ℤ => ((freq T k)^2 + b)^(-s)) := by
  let c := 2 * Real.pi / T
  have hc : 0 < c := by unfold c; positivity
  refine ((Real.summable_abs_int_rpow (show 1 < 2 * s by linarith)).mul_left
    ((c ^ 2) ^ (-s))).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have he : freq T k ^ 2 = c ^ 2 * |(k : ℝ)| ^ 2 := by
    rw [sq_abs]
    unfold c freq
    ring
  rw [Real.norm_of_nonneg (by positivity), he, show -(2 * s) = (↑(2 : ℕ) : ℝ) * -s by
    norm_num, Real.rpow_natCast_mul (abs_nonneg _), ← Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right hb.le) (by linarith)

theorem summable {s T b : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T) (hb : 0 < b) :
    Summable (fun k : ℤ => ((freq T k)^2 + b)^(-s)) :=
  summable_of_half_lt hs.1 hT hb

end ConformalQFT.Circle
