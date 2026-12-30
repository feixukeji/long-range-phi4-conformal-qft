import ConformalQFT.CircleGreen
import ConformalQFT.CircleStieltjes

/-! Reflection positivity of the fractional covariance on the time circle. -/

namespace ConformalQFT.Circle

open MeasureTheory
open scoped ComplexConjugate

private noncomputable def mode (T : ℝ) {n : ℕ} (t : Fin n → ℝ) (a : Fin n → ℂ) (k : ℤ) : ℝ :=
  ∑ i, ∑ j, (conj (a i) * a j).re * (T⁻¹ * Real.cos (freq T k * (t i + t j)))

private lemma hasSum_form {s T b : ℝ} (hs : 1/2 < s) (hT : 0 < T) (hb : 0 < b)
    {n : ℕ} (t : Fin n → ℝ) (a : Fin n → ℂ) :
    HasSum (fun k : ℤ => ((freq T k)^2 + b)^(-s) * mode T t a k)
      (∑ i, ∑ j, (conj (a i) * a j).re * kernel s T b (t i + t j)) := by
  simp only [mode, Finset.mul_sum]
  refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
  have hc : Summable (fun k : ℤ =>
      ((freq T k)^2 + b)^(-s) * Real.cos (freq T k * (t i + t j))) := by
    refine (summable_of_half_lt hs hT hb).of_norm_bounded fun k => ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  unfold kernel
  refine ((hc.hasSum.mul_left T⁻¹).mul_left _).congr_fun fun k => ?_
  ring

theorem positive {s T b : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T) (hb : 0 < b)
    (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) (T/2)) (a : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (a i) * a j * (kernel s T b (t i + t j) : ℂ)).re := by
  have h := hasSum_form hs.1 hT hb t a
  have hf : 0 ≤ ∑ i, ∑ j, (conj (a i) * a j).re * kernel s T b (t i + t j) := by
    rw [← h.tsum_eq]
    refine stieltjes_nonneg ⟨by linarith [hs.1], hs.2⟩ (fun k => by positivity)
      h.summable fun r hr => ?_
    have hbr := add_pos hb hr
    have hp := resolvent_positive hT hbr t ht a
    rw [← (hasSum_form (show (1:ℝ)/2 < 1 by norm_num) hT hbr t a).tsum_eq] at hp
    simpa only [Real.rpow_neg_one, add_assoc] using hp
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using hf

end ConformalQFT.Circle
