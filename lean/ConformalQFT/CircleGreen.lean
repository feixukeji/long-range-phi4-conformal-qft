import ConformalQFT.CircleBasic
import Mathlib.Analysis.Fourier.AddCircle

/-! The ordinary resolvent on the time circle. We compute its Fourier coefficients
on a closed period and then split the reflected kernel into two rank-one kernels. -/

namespace ConformalQFT.Circle

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

private def green (T w x : ℝ) : ℝ :=
  Real.exp (-w * x) + Real.exp (-w * (T - x))

private def denom (T w : ℝ) : ℝ := 2 * w * (1 - Real.exp (-w * T))

private lemma green_ends (T w : ℝ) : green T w 0 = green T w T := by
  simp [green, add_comm]

private lemma deriv_algebra (p w z u v : ℂ) :
    -p * Complex.I * z * ((-w + p * Complex.I) * u + (w + p * Complex.I) * v) +
      z * ((-w + p * Complex.I) * (u * -w) + (w + p * Complex.I) * (v * w)) =
    (p^2 + w^2) * (z * (u + v)) := by
  linear_combination -p^2 * z * (u + v) * Complex.I_sq

/-- A primitive after multiplying by the eigenvalue. No division by the frequency
is needed, so the computation includes the constant Fourier coefficient. -/
private def primitive (T w : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  fourier (-k) (x : AddCircle T) *
    ((-(w : ℂ) + (freq T k : ℂ) * Complex.I) * (Real.exp (-w * x) : ℂ) +
     ((w : ℂ) + (freq T k : ℂ) * Complex.I) * (Real.exp (-w * (T - x)) : ℂ))

private lemma deriv_primitive (T w : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (primitive T w k)
      (↑(freq T k ^ 2 + w^2) * (fourier (-k) (x : AddCircle T) * (green T w x : ℂ))) x := by
  have hF := hasDerivAt_fourier_neg T k x
  rw [show -2 * (Real.pi : ℂ) * Complex.I * k / T = -(freq T k : ℂ) * Complex.I by
    unfold freq; push_cast; ring] at hF
  have hu : HasDerivAt (fun y : ℝ => (Real.exp (-w * y) : ℂ))
      ((Real.exp (-w * x) : ℂ) * -(w : ℂ)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (-w)).exp.ofReal_comp
  have hv : HasDerivAt (fun y : ℝ => (Real.exp (-w * (T - y)) : ℂ))
      ((Real.exp (-w * (T - x)) : ℂ) * w) x := by
    simpa using (((hasDerivAt_id' x).const_sub T).const_mul (-w)).exp.ofReal_comp
  unfold primitive green
  simp only [Complex.ofReal_add, Complex.ofReal_pow]
  rw [← deriv_algebra]
  exact hF.mul ((hu.const_mul _).add (hv.const_mul _))

private lemma green_integral (T w : ℝ) (k : ℤ) :
    (↑(freq T k ^ 2 + w^2) : ℂ) *
      (∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) * (green T w x : ℂ)) =
    (denom T w : ℂ) := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_primitive T w k x)]
  · unfold primitive denom
    rw [AddCircle.coe_period, AddCircle.coe_zero, fourier_eval_zero, sub_self, sub_zero,
      mul_zero, Real.exp_zero]
    push_cast
    ring
  · apply Continuous.intervalIntegrable
    have hF : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle T)) :=
      (fourier (-k)).continuous.comp (AddCircle.continuous_mk' T)
    unfold green
    fun_prop

private lemma green_coeff {T w : ℝ} [Fact (0 < T)] (hw : 0 < w) (k : ℤ) :
    fourierCoeff (AddCircle.liftIco T 0 (fun x => (green T w x : ℂ))) k =
      ↑(T⁻¹ * denom T w * (freq T k ^ 2 + w^2)⁻¹) := by
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, zero_add, sub_zero]
  simp only [smul_eq_mul, Complex.real_smul, one_div,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  congr 1
  have he : (↑(freq T k ^ 2 + w^2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity :
    freq T k ^ 2 + w^2 ≠ 0)
  rw [eq_mul_inv_iff_mul_eq₀ he, mul_comm]
  exact green_integral T w k

private lemma fourier_re (T x : ℝ) (k : ℤ) :
    (fourier k (x : AddCircle T)).re = Real.cos (freq T k * x) := by
  rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
  unfold freq
  push_cast
  congr 2
  ring

private lemma green_series {T w x : ℝ} (hT : 0 < T) (hw : 0 < w) (hx : x ∈ Set.Icc 0 T) :
    denom T w * kernel 1 T (w^2) x = green T w x := by
  let _ := Fact.mk hT
  let F : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T 0 (fun y => (green T w y : ℂ)),
      AddCircle.liftIco_zero_continuous (by rw [green_ends]) (by unfold green; fun_prop)⟩
  have hf (k : ℤ) : fourierCoeff F k = ↑(T⁻¹ * denom T w * (freq T k ^ 2 + w^2)⁻¹) :=
    green_coeff hw k
  have hsum : Summable (fourierCoeff F) := by
    simp only [funext hf, Complex.summable_ofReal]
    apply Summable.mul_left
    simpa only [Real.rpow_neg_one] using
      summable_of_half_lt (show (1:ℝ)/2 < 1 by norm_num) hT (sq_pos_of_pos hw)
  have hx' : F (x : AddCircle T) = (green T w x : ℂ) := by
    have happ {y : ℝ} (hy : y ∈ Set.Ico 0 T) : F (y : AddCircle T) = (green T w y : ℂ) :=
      AddCircle.liftIco_zero_coe_apply (f := fun z => (green T w z : ℂ)) hy
    rcases hx.2.eq_or_lt with rfl | h
    · rw [AddCircle.coe_period, ← AddCircle.coe_zero, happ ⟨le_rfl, hT⟩, green_ends]
    · exact happ ⟨hx.1, h⟩
  have h := Complex.hasSum_re (has_pointwise_sum_fourier_series_of_summable hsum x)
  simp only [hf, hx', smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, fourier_re] at h
  rw [← h.tsum_eq, kernel, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Real.rpow_neg_one]
  ring

private lemma rank_one {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (conj (a i) * a j).re * (u i * u j) := by
  refine le_of_le_of_eq (add_nonneg (sq_nonneg (∑ i, (a i).re * u i))
    (sq_nonneg (∑ i, (a i).im * u i))) ?_
  simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Positivity of the reflected resolvent, with both boundary points included. -/
theorem resolvent_positive {T b : ℝ} (hT : 0 < T) (hb : 0 < b)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) (T/2)) (a : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, (conj (a i) * a j).re * kernel 1 T b (t i + t j) := by
  let w := Real.sqrt b
  have hw : 0 < w := Real.sqrt_pos.mpr hb
  have hD : 0 < denom T w := by
    have he : Real.exp (-w * T) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hw) hT)
    exact mul_pos (by positivity) (sub_pos.mpr he)
  let u (i : Fin n) := Real.exp (-w * t i)
  let v (i : Fin n) := Real.exp (-w * (T / 2 - t i))
  have he (i j : Fin n) :
      denom T w * kernel 1 T b (t i + t j) = u i * u j + v i * v j := by
    have hij : t i + t j ∈ Set.Icc (0 : ℝ) T :=
      ⟨add_nonneg (ht i).1 (ht j).1, by linarith [(ht i).2, (ht j).2]⟩
    have hg := green_series hT hw hij
    rw [show w^2 = b from Real.sq_sqrt hb.le] at hg
    rw [hg]
    unfold green u v
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  apply nonneg_of_mul_nonneg_right _ hD
  refine le_of_le_of_eq (add_nonneg (rank_one a u) (rank_one a v)) ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← he]
  ring

end
end ConformalQFT.Circle
