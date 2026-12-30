import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! The periodized one-dimensional resolvent, obtained by taking the
imaginary part of the paired partial fractions for the cotangent. -/
open Set Filter Topology
open scoped Real
namespace ConformalQFT.Lattice.Shell
noncomputable section
set_option maxHeartbeats 1500000

private lemma cot_im (x y : ℝ) :
    -(Complex.cot ((x:ℂ) + (y:ℂ)*Complex.I)).im =
      Real.sinh (2*y) / (Real.cosh (2*y) - Real.cos (2*x)) := by
  have h₁ : 2 * ((Real.sin x * Real.cosh y)^2 + (Real.cos x * Real.sinh y)^2) =
      Real.cosh (2*y) - Real.cos (2*x) := by
    rw [Real.cosh_two_mul,Real.cos_two_mul]
    linear_combination 2 * (Real.cosh y)^2 * Real.sin_sq_add_cos_sq x +
      (1 - 2 * (Real.cos x)^2) * Real.cosh_sq_sub_sinh_sq y
  have h₂ : -( - (Real.sin x * Real.sinh y) * (Real.sin x * Real.cosh y) -
      Real.cos x * Real.cosh y * (Real.cos x * Real.sinh y)) * 2 = Real.sinh (2*y) := by
    rw [Real.sinh_two_mul]
    linear_combination 2 * Real.sinh y * Real.cosh y * Real.sin_sq_add_cos_sq x
  rw [Complex.cot,Complex.div_im,← sub_div,← neg_div,Complex.normSq_apply,
    Complex.cos_add_mul_I,Complex.sin_add_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh]
  simp only [← Complex.ofReal_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,sub_zero,zero_sub,zero_add,add_zero,← sq]
  rw [← h₁,← h₂,mul_comm _ (2:ℝ),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private def argument (θ r : ℝ) : ℂ :=
  ((θ / (2*π) : ℝ) : ℂ) + ((r / (2*π) : ℝ) : ℂ) * Complex.I

private lemma off_poles (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    argument θ r ∈ Complex.integerComplement := by
  rintro ⟨n,h⟩
  have hi := congrArg Complex.im h
  simp only [argument,Complex.intCast_im,Complex.add_im,Complex.ofReal_im,
    Complex.mul_I_im,Complex.ofReal_re,zero_add] at hi
  exact (by positivity : 0 < r/(2*π)).ne hi

private lemma scaled_cot (θ r : ℝ) :
    -(((π:ℂ) * Complex.cot (π * argument θ r)).im) / π =
      Real.sinh r / (Real.cosh r - Real.cos θ) := by
  have h (x : ℝ) : π * (x / (2*π)) = x/2 := by field_simp
  unfold argument
  rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    ← mul_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero,mul_add,← mul_assoc,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,h,h,cot_im,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

def periodTerm (θ r : ℝ) (j : ℤ) := 2*r / ((θ+2*π*j)^2 + r^2)

private lemma inverse_im (θ r : ℝ) (j : ℤ) :
    -((1 / (argument θ r + j) : ℂ).im) / π = periodTerm θ r j := by
  rw [one_div,Complex.inv_im,Complex.normSq_apply]
  simp only [argument,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    neg_zero,add_zero,zero_add,← neg_div,neg_neg]
  rw [show (θ / (2*π) + (j:ℝ)) * (θ / (2*π) + j) + r / (2*π) * (r / (2*π)) =
    ((θ + 2*π*j)^2 + r^2) / (2*π)^2 by field_simp]
  unfold periodTerm
  rw [div_div_eq_mul_div,div_right_comm]
  congr 1
  field_simp

private lemma paired_sum {f : ℤ → ℝ} (hp : ∀ j, 0 ≤ f j) {a : ℝ}
    (hs : HasSum (fun n : ℕ => f (-(n+1)) + f (n+1)) (a - f 0)) :
    HasSum f a := by
  have hn := Summable.of_nonneg_of_le (fun n : ℕ => hp (-(n+1)))
    (fun n => le_add_of_nonneg_right (hp (n+1))) hs.summable
  have ht : Summable (fun n : ℕ => f n) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Summable.of_nonneg_of_le (fun n : ℕ => hp (n+1))
        (fun n => le_add_of_nonneg_left (hp (-(n+1)))) hs.summable)
  have ht' : Summable (fun n : ℕ => f (n+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr ht
  have hv := (hn.hasSum.add ht'.hasSum).unique hs
  have hu := HasSum.of_nat_of_neg_add_one (f := f) ht.hasSum hn.hasSum
  rw [ht.tsum_eq_zero_add] at hu
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at hu
  convert hu using 1
  linarith

/-- The formula is valid at every real angle, including all multiples of
`2π`, because the resolvent mass is strictly positive. -/
theorem periodization (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (periodTerm θ r) (Real.sinh r / (Real.cosh r - Real.cos θ)) := by
  have hx := off_poles θ hr
  have hc := (summable_cotTerm hx).hasSum
  rw [show ∑' n, cotTerm (argument θ r) n =
      (π:ℂ) * Complex.cot (π * argument θ r) - 1 / argument θ r from (cot_series_rep' hx).symm]
    at hc
  have hl := (Complex.hasSum_im hc).neg.div_const π
  rw [Complex.sub_im,neg_sub',sub_div,scaled_cot,
    show -((1 / argument θ r : ℂ).im) / π = periodTerm θ r 0 by
      simpa only [Int.cast_zero,add_zero] using inverse_im θ r 0] at hl
  refine paired_sum (fun j => by unfold periodTerm; positivity) (hl.congr_fun fun n => ?_)
  rw [← inverse_im,← inverse_im,cotTerm,Complex.add_im,neg_add ((1 / _ : ℂ).im),add_div]
  simp only [Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,sub_eq_add_neg]

end
end ConformalQFT.Lattice.Shell
