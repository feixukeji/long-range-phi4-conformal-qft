import ConformalPhi4.PremiseNormalization
import ConformalPhi4.Statement

/-! 白噪声核的傅里叶幅度及其一致上下界。 -/

open MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4.Flow.FC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 归一化乘子在单位 Fourier 射线上的表达式。 -/
noncomputable def noiseWeight (G : 𝓢(E, ℝ)) (e : E) (a : ℝ) : ℝ :=
  (2 * Real.pi) ^ a * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * ‖𝓕 (toC G) (t • e)‖ ^ 2

private lemma noiseProfile_integrable (H : 𝓢(E, ℂ)) {e : E} (he : ‖e‖ = 1) :
    IntegrableOn (fun t : ℝ => (1 + t) * ‖H (t • e)‖ ^ 2) (Ioi 0) := by
  let T : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hT (t : ℝ) : T t = t • e := rfl
  have hTi : Isometry T := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← T.map_sub, hT, norm_smul, he, mul_one]
  let h : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℝ T.hasTemperateGrowth hTi.antilipschitz H
  have hh (t : ℝ) : h t = H (t • e) := rfl
  let C := (SchwartzMap.seminorm ℝ 0 0) h
  have hbase : Integrable fun t : ℝ => (1 + ‖t‖) * ‖h t‖ := by
    refine ((h.integrable_pow_mul volume 0).add (h.integrable_pow_mul volume 1)).congr
      (Eventually.of_forall fun t => ?_)
    simp [add_mul]
  have hc : Continuous fun t : ℝ => (1 + t) * ‖H (t • e)‖ ^ 2 :=
    (continuous_const.add continuous_id).mul
      ((H.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2)
  refine (hbase.const_mul C).integrableOn.mono' hc.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hh, Real.norm_eq_abs t, abs_of_pos ht0]
  calc
    (1 + t) * ‖h t‖ ^ 2 = ‖h t‖ * ((1 + t) * ‖h t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ h t) (by positivity)

/-- 对 `1 ≤ a ≤ 2`，傅里叶归一化的平方幅度有一致正上下界。 -/
theorem noiseWeight_uniform (G : 𝓢(E, ℝ)) {e : E} (he : ‖e‖ = 1)
    (hG : 0 < ∫ x, G x) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ a ∈ Icc (1 : ℝ) 2, lo ≤ noiseWeight G e a ∧ noiseWeight G e a ≤ hi := by
  let H : 𝓢(E, ℂ) := 𝓕 (toC G)
  let f (t : ℝ) := ‖H (t • e)‖ ^ 2
  have hf : Continuous f := (H.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2
  have hn (t : ℝ) : 0 ≤ f t := sq_nonneg _
  have hF0 : H 0 = Complex.ofReal (∫ x, G x) := by
    change 𝓕 (toC G : E → ℂ) 0 = _
    rw [Real.fourier_eq']
    simpa [toC] using (integral_complex_ofReal (μ := (volume : Measure E)) (f := fun x => G x))
  have h0 : 0 < f 0 := by
    dsimp [f]
    rw [zero_smul, hF0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
    positivity
  obtain ⟨lo, hi, hlo, hm⟩ := mellin_uniform hf hn h0 (noiseProfile_integrable H he)
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨lo, (2 * Real.pi) ^ (2 : ℝ) * hi, hlo, ?_⟩
  intro a ha
  obtain ⟨hl, hh⟩ := hm (a - 1) ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hpos := hlo.le.trans hl
  change lo ≤ (2 * Real.pi) ^ a * (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * f t) ∧ _ ≤ _
  exact ⟨hl.trans (le_mul_of_one_le_left hpos (Real.one_le_rpow hpi (by linarith [ha.1]))),
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le hpi ha.2) hh hpos (Real.rpow_nonneg (by positivity) _)⟩

/-- 改变白噪声核的幅度时，协方差归一化乘子按幅度的平方变化。 -/
theorem noiseWeight_smul (G : 𝓢(E, ℝ)) (e : E) (a c : ℝ) :
    noiseWeight (c • G) e a = c ^ 2 * noiseWeight G e a := by
  have heq : toC (c • G) = c • toC G := map_smul (SchwartzMap.postcompCLM Complex.ofRealCLM) c G
  simp only [noiseWeight, heq, FourierTransform.fourier_smul,
    smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [show ∀ t : ℝ, t ^ (a - 1) * (c ^ 2 * ‖𝓕 (toC G) (t • e)‖ ^ 2) =
    c ^ 2 * (t ^ (a - 1) * ‖𝓕 (toC G) (t • e)‖ ^ 2) by intro t; ring]
  rw [integral_const_mul]
  ring

/-- 归一化幅度可在 Fourier 指数取定之前以两个正常数夹住。 -/
theorem exists_noise_amplitude (G : 𝓢(E, ℝ)) {e : E} (he : ‖e‖ = 1)
    (hG : 0 < ∫ x, G x) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ a ∈ Icc (1 : ℝ) 2,
      ∃ t ∈ Icc lo hi, noiseWeight (t • G) e a = 1 := by
  obtain ⟨lo, hi, hlo, hb⟩ := noiseWeight_uniform G he hG
  have hhi : 0 < hi := by
    obtain ⟨h₁, h₂⟩ := hb 1 (by constructor <;> norm_num)
    exact hlo.trans_le (h₁.trans h₂)
  refine ⟨(Real.sqrt hi)⁻¹, (Real.sqrt lo)⁻¹, inv_pos.mpr (Real.sqrt_pos.2 hhi), ?_⟩
  intro a ha
  obtain ⟨h₁, h₂⟩ := hb a ha
  have hp : 0 < noiseWeight G e a := hlo.trans_le h₁
  refine ⟨(Real.sqrt (noiseWeight G e a))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · exact inv_anti₀ (Real.sqrt_pos.2 hp) (Real.sqrt_le_sqrt h₂)
  · exact inv_anti₀ (Real.sqrt_pos.2 hlo) (Real.sqrt_le_sqrt h₁)
  · rw [noiseWeight_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

end ConformalPhi4.Flow.FC
