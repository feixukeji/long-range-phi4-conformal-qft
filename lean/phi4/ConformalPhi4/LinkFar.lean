/-
远处的矩：倾斜的 Gauss 测度下 `E|X(y)|` 对 `y` 一致的粗界。
-/
import ConformalPhi4.LinkMeas

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap FourierTransform

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas

lemma covForm_nonneg (Δ : ℝ) (f : 𝓢(R3, ℝ)) : 0 ≤ covForm Δ f := integral_nonneg fun k => by have := Real.pi_pos; positivity

/-- 二次型平移不变。 -/
lemma covForm_tr (Δ : ℝ) (x : R3) (f : 𝓢(R3, ℝ)) : covForm Δ (tr x f) = covForm Δ f := by
  unfold covForm
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  congr 2
  have h1 : ((toC (tr x f) : 𝓢(R3, ℂ)) : R3 → ℂ) = (toC f : R3 → ℂ) ∘ fun v => v + -x := by
    funext v; show ((tr x f v : ℝ) : ℂ) = _; rw [tr_apply, sub_eq_add_neg]; rfl
  have h2 := congrFun (VectorFourier.fourierIntegral_comp_add_right (μ := (volume : Measure R3)) Real.fourierChar (innerₗ R3) (toC f : R3 → ℂ) (-x)) k
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, h1]
  have h3 : ∀ g : R3 → ℂ, 𝓕 g k = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3) g k := fun g => rfl
  rw [h3, h3, h2, Circle.norm_smul]

/-- 一个试验函数处的分布。 -/
lemma law_one {Δ : ℝ} {μ : Measure (Field R3)} (hμ : IsFractionalGaussian Δ μ) (f : 𝓢(R3, ℝ)) : μ.map (fun φ : Field R3 => φ f) = gaussianReal 0 (Real.toNNReal (covForm Δ f)) := by
  have := hμ.1
  have hm : Measurable fun φ : Field R3 => φ f := (FieldBorel.cont_ev f).measurable
  have := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h := hμ.2 (t • f)
  rw [covForm_smul] at h
  rw [Real.coe_toNNReal _ (covForm_nonneg Δ f)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun φ => ?_)) (h.trans ?_)
  · beta_reduce; rw [map_smul, smul_eq_mul]; push_cast; congr 1; ring
  · congr 1; push_cast; ring

/-- 指数矩。 -/
lemma exp_abs {Δ : ℝ} {μ : Measure (Field R3)} (hμ : IsFractionalGaussian Δ μ) (f : 𝓢(R3, ℝ)) : ∫⁻ φ, ENNReal.ofReal (Real.exp |φ f|) ∂μ ≤ ENNReal.ofReal (2 * Real.exp (covForm Δ f / 2)) := by
  have hm : Measurable fun φ : Field R3 => φ f := (FieldBorel.cont_ev f).measurable
  have h0 := covForm_nonneg Δ f
  set v := Real.toNNReal (covForm Δ f) with hv
  have h1 : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(gaussianReal 0 v) = ENNReal.ofReal (Real.exp (covForm Δ f * t ^ 2 / 2)) := fun t => by
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
    have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    rw [mgf] at h3
    simp only [id, zero_mul, zero_add] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le), h3, hv, Real.coe_toNNReal _ h0]
  have hme : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp |x|) := by fun_prop
  rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (Real.exp |x|)) hme hm, law_one hμ f]
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (1 * x)) + ENNReal.ofReal (Real.exp ((-1) * x))) ∂(gaussianReal 0 v) := lintegral_mono fun x => by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · rw [one_mul]; linarith [Real.exp_pos ((-1) * x)]
        · rw [neg_one_mul]; linarith [Real.exp_pos (1 * x)]
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), h1, h1, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; norm_num; ring

/-- 熵的不等式：密度 `≤ e^Λ` 时。 -/
lemma ent_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A X : Ω → ℝ} (hA : Measurable A) (hi : Integrable (fun x => Real.exp (-A x)) μ) (hX : Measurable X)
    {Λ Z₀ : ℝ} (hΛ : 0 ≤ Λ) (hZ₀ : 0 < Z₀) (hZ : Z₀ ≤ ∫ x, Real.exp (-A x) ∂μ) (hΛA : ∀ x, Real.exp (-A x) ≤ Real.exp Λ * Z₀) :
    ∫⁻ x, ENNReal.ofReal |X x| ∂(μ.tilted fun x => -A x) ≤ ENNReal.ofReal Λ + ∫⁻ x, ENNReal.ofReal (Real.exp |X x|) ∂μ := by
  set Z := ∫ x, Real.exp (-A x) ∂μ with hZd
  have hZ0 : 0 < Z := hZ₀.trans_le hZ
  have hA' : Measurable fun x => Real.exp (-A x) := hA.neg.exp
  have hXa : Measurable fun x => |X x| := continuous_abs.measurable.comp hX
  have hpt : ∀ x, Real.exp (-A x) / Z * |X x| ≤ Real.exp (-A x) / Z * Λ + Real.exp |X x| := fun x => by
    set h := Real.exp (-A x) / Z with hh
    have h0 : 0 < h := div_pos (Real.exp_pos _) hZ0
    have h1 : Real.log h ≤ Λ := by
      rw [Real.log_le_iff_le_exp h0, hh, div_le_iff₀ hZ0]
      exact (hΛA x).trans (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le)
    have h2 : h * (|X x| - Real.log h) ≤ Real.exp |X x| := by
      have h3 := Real.add_one_le_exp (|X x| - Real.log h)
      have h4 : Real.exp |X x| = h * Real.exp (|X x| - Real.log h) := by rw [Real.exp_sub, Real.exp_log h0]; field_simp
      rw [h4]; exact mul_le_mul_of_nonneg_left (by linarith) h0.le
    have h5 := mul_le_mul_of_nonneg_left h1 h0.le
    linarith
  rw [Measure.tilted, lintegral_withDensity_eq_lintegral_mul _ ((hA'.div_const _).ennreal_ofReal) hXa.ennreal_ofReal]
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (-A x) / Z) * ENNReal.ofReal Λ + ENNReal.ofReal (Real.exp |X x|)) ∂μ := lintegral_mono fun x => by
        show ENNReal.ofReal (Real.exp (-A x) / Z) * ENNReal.ofReal |X x| ≤ _
        have h0 : 0 ≤ Real.exp (-A x) / Z := (div_pos (Real.exp_pos _) hZ0).le
        rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (mul_nonneg h0 hΛ) (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (-A x) / Z) ∂μ) * ENNReal.ofReal Λ + ∫⁻ x, ENNReal.ofReal (Real.exp |X x|) ∂μ := by
        rw [lintegral_add_left ((hA'.div_const _).ennreal_ofReal.mul_const _), lintegral_mul_const _ (hA'.div_const _).ennreal_ofReal]
    _ = _ := by
        have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-A x) / Z) ∂μ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ fun x => (div_pos (Real.exp_pos _) hZ0).le), integral_div, div_self hZ0.ne', ENNReal.ofReal_one]
        rw [h1, one_mul]

variable {D : CD} {ρ : Mollifier R3} {ℓ : ℝ} {a : ℝ} (ha : 0 < a)

/-- 单位尺度的场在一点的指数矩，与点无关。 -/
lemma Xm_exp {μ : Measure (Field R3)} (hμ : IsFractionalGaussian D.Δ μ)  (y : E3) : ∫⁻ φ, ENNReal.ofReal (Real.exp |Xm ha D ρ ℓ φ y|) ∂μ ≤ ENNReal.ofReal (2 * Real.exp (((a * ℓ) ^ D.Δ) ^ 2 * covForm D.Δ (r0 ρ ha) / 2)) := by
  have e : ∀ φ : Field R3, Xm ha D ρ ℓ φ y = φ ((a * ℓ) ^ D.Δ • tr ((a * ℓ) • WithLp.toLp 2 y) (r0 ρ ha)) := fun φ => by
    rw [map_smul, Xm, smear_eq]; rfl
  simp only [e]
  refine (exp_abs hμ _).trans (le_of_eq ?_)
  rw [covForm_smul, covForm_tr]

end FC

end Flow

end ConformalPhi4
