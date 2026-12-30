import ConformalPhi4.PremiseMollifier

/-! 分数协方差二次型的尺度换元和裸 Wick 方差。 -/

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace ConformalPhi4.Flow.FC

private lemma fourier_normalized_scale {s : ℝ} (hs : 0 < s) (h h' : 𝓢(R3, ℝ))
    (e : ∀ w, h' w = (s ^ 3)⁻¹ * h (s⁻¹ • w)) (k : R3) :
    𝓕 (toC h') k = 𝓕 (toC h) (s • k) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  let f (v : R3) := Complex.exp (((-2 * Real.pi * ⟪v, s • k⟫ : ℝ) : ℂ) * Complex.I) • (toC h v)
  have hscale := Measure.integral_comp_inv_smul (volume : Measure R3) f s
  rw [show Module.finrank ℝ R3 = 3 by simp, abs_of_pos (pow_pos hs _)] at hscale
  have hpoint (v : R3) :
      Complex.exp (((-2 * Real.pi * ⟪v, k⟫ : ℝ) : ℂ) * Complex.I) • (toC h' v) =
        (s ^ (3 : ℕ))⁻¹ • f (s⁻¹ • v) := by
    have hi : ⟪s⁻¹ • v, s • k⟫ = ⟪v, k⟫ := by
      rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    simp only [f, hi, smul_eq_mul, Complex.real_smul, toC, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, e, Complex.ofReal_mul]
    ring
  simp_rw [hpoint]
  rw [integral_smul, hscale, smul_smul, inv_mul_cancel₀ (pow_pos hs 3).ne', one_smul]

/-- 分数协方差二次型在保质量的试验函数伸缩下按 `s^{-2Δ}` 缩放。 -/
lemma covForm_scale {Δ : ℝ} {s : ℝ} (hs : 0 < s) (h h' : 𝓢(R3, ℝ))
    (e : ∀ w, h' w = (s ^ 3)⁻¹ * h (s⁻¹ • w)) :
    covForm Δ h' = s ^ (-(2 * Δ)) * covForm Δ h := by
  unfold covForm
  rw [show Module.finrank ℝ R3 = 3 by simp]
  push_cast
  let f (k : R3) := ‖𝓕 (toC h) k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-(3 - 2 * Δ))
  have h1 := Measure.integral_comp_smul (volume : Measure R3) f s
  rw [show Module.finrank ℝ R3 = 3 by simp, abs_of_pos (inv_pos.mpr (pow_pos hs _)),
    smul_eq_mul] at h1
  have hpoint (k : R3) : ‖𝓕 (toC h') k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-(3 - 2 * Δ)) =
      s ^ (3 - 2 * Δ) * f (s • k) := by
    rw [fourier_normalized_scale hs h h' e]
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      show 2 * Real.pi * (s * ‖k‖) = s * (2 * Real.pi * ‖k‖) by ring,
      Real.mul_rpow hs.le (by positivity)]
    have hpow : s ^ (3 - 2 * Δ) * s ^ (-(3 - 2 * Δ)) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    calc _ = (s ^ (3 - 2 * Δ) * s ^ (-(3 - 2 * Δ))) *
              (‖𝓕 (toC h) (s • k)‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-(3 - 2 * Δ))) := by
            rw [hpow, one_mul]
      _ = _ := by ring
  simp_rw [hpoint]
  rw [integral_const_mul, h1, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
  push_cast
  congr 1
  ring

/-- 原磨光函数的裸 Wick 方差搬到长度 `aℓ` 的单位坐标。 -/
theorem scaled_bare_wick (ρ : Mollifier R3) (Δ : ℝ) {a ℓ : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) :
    (ρ.scaled hℓ).wickConst Δ one_pos = (a * ℓ) ^ (2 * Δ) * ρ.wickConst Δ ha := by
  have hs : 0 < a * ℓ := mul_pos ha hℓ
  unfold Mollifier.wickConst
  let f := ((ρ.scaled hℓ).hasCompactSupport_shift one_pos 0).toSchwartzMap
    ((ρ.scaled hℓ).contDiff_shift 1 0)
  let f' := (ρ.hasCompactSupport_shift ha 0).toSchwartzMap (ρ.contDiff_shift a 0)
  change covForm Δ f = (a * ℓ) ^ (2 * Δ) * covForm Δ f'
  have hscale : covForm Δ f' = (a * ℓ) ^ (-(2 * Δ)) * covForm Δ f := by
    refine covForm_scale hs f f' fun w => ?_
    change ρ.shift a 0 w = ((a * ℓ) ^ (3 : ℕ))⁻¹ * (ρ.scaled hℓ).shift 1 0 ((a * ℓ)⁻¹ • w)
    simp only [Mollifier.shift, show Module.finrank ℝ R3 = 3 by simp, Mollifier.scaled_apply,
      inv_one, one_pow, one_mul, one_smul, zero_sub]
    rw [← smul_neg, smul_smul]
    have hsmul : ℓ * (a * ℓ)⁻¹ = a⁻¹ := by field_simp
    rw [hsmul]
    field_simp
  rw [hscale, ← mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul]

end ConformalPhi4.Flow.FC
