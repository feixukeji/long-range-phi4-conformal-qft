import ConformalQFT.PlanarWeight

/-! The absolutely convergent real Fourier series for the covariance in (2.1). -/

namespace ConformalQFT.Twist

open ConformalPhi4 MeasureTheory
open scoped InnerProductSpace SchwartzMap FourierTransform

noncomputable def spectral (s T : ℝ) (f : 𝓢(R2,ℝ)) (x : R3) (z : Index × ℤ) : ℝ :=
  weight T f z.1 * ((Circle.freq T z.2)^2 + b T z.1)^(-s) *
    Real.cos (Circle.freq T z.2 * x 0 + angle T z.1 x)

/-- The absolute majorant is independent of the point in the fundamental cube. -/
lemma spectral_coeff_sum {s T : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (f : 𝓢(R2,ℝ)) :
    Summable (fun z : Index × ℤ => weight T f z.1 * ((Circle.freq T z.2)^2 + b T z.1)^(-s)) := by
  have hd : 0 < (Real.pi / T)^2 := by positivity
  have ht := Circle.summable hs hT hd
  have hp := (weight_sum hT f).mul_of_nonneg ht (weight_pos T f) (fun k => by dsimp; positivity)
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) hp
  · exact mul_nonneg (weight_pos T f _) (Real.rpow_nonneg
      (add_nonneg (sq_nonneg _) (b_pos hT _).le) _)
  · refine mul_le_mul_of_nonneg_left ?_ (weight_pos T f _)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right (b_lower T z.1) _)
      (by linarith [hs.1])

/-- Pair `k` and `-k` in the time variable to remove the sine terms. The same
identity holds for the fixed point `k = 0`. -/
private lemma spectral_fiber (s T : ℝ) (f : 𝓢(R2,ℝ)) (x : R3) (m : Index)
    (h : Summable (fun k : ℤ => spectral s T f x (m, k))) :
    (∑' k : ℤ, spectral s T f x (m, k)) = weight T f m * Real.cos (angle T m x) *
      ∑' k : ℤ, ((Circle.freq T k)^2 + b T m)^(-s) * Real.cos (Circle.freq T k * x 0) := by
  have pair (k : ℤ) :
      spectral s T f x (m, k) + spectral s T f x (m, -k) =
        2 * (weight T f m * Real.cos (angle T m x)) *
          (((Circle.freq T k)^2 + b T m)^(-s) * Real.cos (Circle.freq T k * x 0)) := by
    have he : Circle.freq T (-k) = -Circle.freq T k := by simp [Circle.freq, neg_div]
    simp only [spectral, he, neg_sq, neg_mul, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  have hn : Summable (fun k : ℤ => spectral s T f x (m, -k)) := h.comp_injective neg_injective
  have he : (∑' k : ℤ, spectral s T f x (m, -k)) = ∑' k : ℤ, spectral s T f x (m, k) :=
    (Equiv.neg ℤ).tsum_eq (fun k => spectral s T f x (m, k))
  have hsum := h.tsum_add hn
  rw [he, ← two_mul] at hsum
  simp_rw [pair, tsum_mul_left, mul_assoc (2:ℝ)] at hsum
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hsum.symm

theorem spectral_sum {s T : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (f : 𝓢(R2,ℝ)) (x : R3) :
    Summable (spectral s T f x) ∧
    cov s T (weight T f) x = T⁻¹^3 * ∑' z, spectral s T f x z := by
  have h : Summable (spectral s T f x) := by
    refine (spectral_coeff_sum hs hT f).of_norm_bounded fun z => ?_
    have hp : 0 ≤ weight T f z.1 * ((Circle.freq T z.2)^2 + b T z.1)^(-s) :=
      mul_nonneg (weight_pos T f _) (Real.rpow_nonneg
        (add_nonneg (sq_nonneg _) (b_pos hT _).le) _)
    rw [spectral, norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
    exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)
  refine ⟨h, ?_⟩
  rw [h.tsum_prod]
  simp_rw [fun m => spectral_fiber s T f x m (h.prod_factor m)]
  unfold cov Circle.kernel
  rw [show T⁻¹^3 = T⁻¹^2 * T⁻¹ by ring, mul_assoc (T⁻¹^2)]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun m => mul_left_comm _ _ _

end ConformalQFT.Twist
