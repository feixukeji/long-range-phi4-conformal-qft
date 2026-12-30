import ConformalPhi4.UV.Tight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! 用有界的余弦检验给出紧性判据。只要求每条射线在原点附近的二次界，
不假设紫外族已有任何矩。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Limit BMS
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {π : Law} [IsProbabilityMeasure π] {f : Test} {B : ℝ}

lemma real_char (π : Law) [IsProbabilityMeasure π] (f : Test) :
    (char π f).re = ∫ φ : Field R3, Real.cos (φ f) ∂π := by
  have hi : Integrable (fun φ : Field R3 => Complex.exp (φ f * Complex.I)) π :=
    Integrable.of_bound (WeakConv.cexp_cont f).aestronglyMeasurable 1
      (ae_of_all _ (WeakConv.cexp_norm f))
  refine (Complex.reCLM.integral_comp_comm hi).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun φ => Complex.exp_ofReal_mul_I_re _)

def Quadratic (π : Law) (f : Test) (B : ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), 1 - (char π (t • f)).re ≤ B*t^2

lemma Quadratic.first (h : Quadratic π f B) (hb : 0 ≤ B) :
    Integrable (fun φ : Field R3 => |φ f|) π ∧
      (∫ φ : Field R3, |φ f| ∂π) ≤ 1 + 2*B := by
  let F := fun t : ℝ => fun φ : Field R3 => |Real.sin (t*φ f)/t|
  have hm (t) : Continuous (F t) := by
    unfold F
    exact ((Real.continuous_sin.comp ((FieldBorel.cont_ev f).const_mul t)).div_const t).abs
  have hn (t φ) : 0 ≤ F t φ := abs_nonneg _
  have hi (t) : Integrable (F t) π :=
    Integrable.of_bound (hm t).aestronglyMeasurable (1/|t|) (ae_of_all _ fun φ => by
      rw [Real.norm_of_nonneg (hn t φ)]
      unfold F
      rw [abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ φ, F t φ ∂π) ≤ 1 + 2*B := by
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht₀
    have hp : 0 < t := ht₀
    let u := fun φ : Field R3 => Real.cos (φ (t • f))
    have hu : Integrable u π :=
      Integrable.of_bound (Real.continuous_cos.comp (FieldBorel.cont_ev _)).aestronglyMeasurable 1
        (ae_of_all _ fun φ => Real.abs_cos_le_one _)
    rw [real_char] at ht
    have h₀ : Integrable (fun φ => 1 + 2 * (1 - u φ) / t^2) π :=
      (integrable_const _).add ((((integrable_const _).sub hu).const_mul _).div_const _)
    refine (integral_mono (hi t) h₀ (fun φ => ?_)).trans ?_
    · let x := t * φ f
      have hh : Real.sin x ^ 2 ≤ 2 * (1 - Real.cos x) := by
        nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (1 - Real.cos x)]
      have ha : F t φ ^ 2 ≤ 2 * (1-u φ) / t^2 := by
        unfold F u
        rw [sq_abs,div_pow,map_smul,smul_eq_mul]
        exact div_le_div_of_nonneg_right hh (sq_nonneg _)
      nlinarith [sq_nonneg (F t φ - 1/2)]
    · have hv : Integrable (fun φ => 2 * (1 - u φ) / t^2) π :=
        (((integrable_const _).sub hu).const_mul _).div_const _
      rw [integral_add (integrable_const _) hv,
        integral_div,integral_const_mul,integral_sub (integrable_const _) hu]
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
      apply add_le_add_right
      rw [div_le_iff₀ (by positivity : 0 < t^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left ht zero_le_two
  let G := fun t φ => ENNReal.ofReal (F t φ)
  have hl (φ : Field R3) : Tendsto (fun t => G t φ) (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal |φ f|)) := by
    have h₁ : Continuous (fun t : ℝ => |Real.sinc (t*φ f)*φ f|) := by fun_prop
    have h₂ := h₁.continuousWithinAt (x := 0) (s := Ioi 0)
    simp only [ContinuousWithinAt,zero_mul,Real.sinc_zero,one_mul] at h₂
    refine (ENNReal.tendsto_ofReal h₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    by_cases hx : φ f = 0
    · simp [F,G,hx]
    · simp only [G,F,Real.sinc_of_ne_zero (mul_ne_zero hp.ne' hx)]
      congr 2
      field_simp
  have h₃ : ∫⁻ φ : Field R3, ENNReal.ofReal |φ f| ∂π ≤ ENNReal.ofReal (1+2*B) := by
    have h₄ := lintegral_liminf_le (μ := π) (u := 𝓝[>] (0:ℝ)) (f := G)
      (fun t => (hm t).measurable.ennreal_ofReal)
    simp_rw [fun φ => (hl φ).liminf_eq] at h₄
    suffices hx : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫⁻ φ, G t φ ∂π) ≤ ENNReal.ofReal (1+2*B) from
      h₄.trans ((liminf_le_liminf hx).trans_eq (liminf_const _))
    filter_upwards [he] with t ht
    exact (ofReal_integral_eq_lintegral_ofReal (hi t) (ae_of_all _ (hn t))).symm.le.trans
      (ENNReal.ofReal_le_ofReal ht)
  have hu : Integrable (fun φ : Field R3 => |φ f|) π :=
    ⟨(FieldBorel.cont_ev f).abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => abs_nonneg _)).mpr
        (h₃.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun _ => abs_nonneg _)] at h₃
  exact ⟨hu,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₃⟩

def probe (i : ℕ) (x : E3) : Test := ((512:ℝ)^i)⁻¹ • Smear.tr (euclid x) (dTest i)

theorem local_of_quadratic (hb : 0 ≤ B) (h : ∀ i x, Quadratic π (probe i x) B) :
    LocalMoment π (1+B) := by
  intro i x
  obtain ⟨hi,he⟩ := (h i x).first hb
  have hp : 0 < (512:ℝ)^i := by positivity
  have eq (φ : Field R3) : |localAt i φ x| = 512^i * |φ (probe i x)| := by
    rw [probe,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
      ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    rfl
  simp_rw [eq]
  rw [integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left (he.trans (by linarith)) hp.le⟩

end
end ConformalPhi4.Flow.FC.UV
