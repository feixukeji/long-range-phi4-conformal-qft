/-
协方差的尺度分解在频率空间的验证：`∫_0^∞ dτ τ^{-2Δ-d-1} ‖h ⋆ G(·/τ)‖² = κ_G C_{-∞}(h, h)`。
-/
import ConformalPhi4.FracGauss2
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace FourierTransform Convolution

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open FracGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace FourCov

/-- 伸缩 `G(·/τ)`。 -/
noncomputable def sc {τ : ℝ} (hτ : τ ≠ 0) (G : 𝓢(E, ℝ)) : 𝓢(E, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.smulLeft (Units.mk0 τ⁻¹ (inv_ne_zero hτ))) G

lemma sc_apply {τ : ℝ} (hτ : τ ≠ 0) (G : 𝓢(E, ℝ)) (x : E) : sc hτ G x = G (τ⁻¹ • x) := rfl

/-- 伸缩后的 Fourier 变换。 -/
lemma sc_ft {τ : ℝ} (hτ : 0 < τ) (G : 𝓢(E, ℝ)) (k : E) : FT E (sc hτ.ne' G) k = (τ ^ Module.finrank ℝ E : ℝ) * FT E G (τ • k) := by
  rw [FT_apply, FT_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have h1 := Measure.integral_comp_inv_smul (volume : Measure E) (fun v => Complex.exp (((-2 * Real.pi * ⟪v, τ • k⟫ : ℝ) : ℂ) * Complex.I) • (toC G v)) τ
  rw [abs_of_pos (by positivity), Complex.real_smul] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [← mul_assoc τ⁻¹ τ, inv_mul_cancel₀ hτ.ne', one_mul]
  rfl

/-- `(h ⋆ G_τ)(z) = ∫ h(w) G((w - z)/τ) dw`。 -/
noncomputable def cvv (τ : ℝ) (h G : 𝓢(E, ℝ)) (z : E) : ℝ := ∫ w, h w * G (τ⁻¹ • (w - z))

/-- **Plancherel。** -/
theorem cvv_sq {τ : ℝ} (hτ : 0 < τ) (h G : 𝓢(E, ℝ)) (hG : ∀ x, G (-x) = G x) :
    (∫ k, ‖FT E h k‖ ^ 2 * (τ ^ (2 * Module.finrank ℝ E) * ‖FT E G (τ • k)‖ ^ 2) = ∫ z, cvv τ h G z ^ 2) ∧ Integrable fun z => cvv τ h G z ^ 2 := by
  set B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ with hB
  set f : 𝓢(E, ℂ) := SchwartzMap.convolution B (toC h) (toC (sc hτ.ne' G)) with hf
  have e1 : ∀ z, f z = ((cvv τ h G z : ℝ) : ℂ) := fun z => by
    rw [hf, SchwartzMap.convolution_apply, convolution_def, cvv, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show ((h w : ℝ) : ℂ) * ((G (τ⁻¹ • (z - w)) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, ← neg_sub w z, smul_neg, hG]
  have e2 : ∀ k, 𝓕 f k = FT E h k * FT E (sc hτ.ne' G) k := fun k => by
    rw [hf, SchwartzMap.fourier_convolution]; rfl
  have e3 : ∀ z, ‖f z‖ ^ 2 = cvv τ h G z ^ 2 := fun z => by rw [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · have h1 := SchwartzMap.integral_norm_sq_fourier f
    simp only [e3] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    beta_reduce
    rw [e2, sc_ft hτ, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  · have h1 : Integrable fun z => ‖f z‖ ^ 2 := (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2)
    simpa only [e3] using h1

end FourCov

end ConformalPhi4
