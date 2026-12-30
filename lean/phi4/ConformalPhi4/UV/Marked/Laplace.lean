import ConformalPhi4.UV.Marked.Transform

/-! 有限胞腔上有界的两端 Laplace 数据给出统一二次界。
长度和测试的缩放都只出现在可测实变量 observe 内。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open BMS Limit
set_option maxHeartbeats 1600000
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {X : E → ℝ}

lemma quadratic [IsProbabilityMeasure μ] (hm : Measurable X) (h₁ : fits μ X 2)
    (h₂ : fits μ X (-2)) (t : ℝ) :
    1 - (fourier μ (fun x => t * X x)).re ≤ (lap μ X 2 + lap μ X (-2)) * t^2 := by
  have hi := phase_int (μ := μ) (hm.const_mul t)
  have hc : Integrable (fun x => (phase (t * X x)).re) μ := hi.re
  have h₀ := Complex.reCLM.integral_comp_comm hi
  change (∫ x, (phase (t * X x)).re ∂μ) = (fourier μ (fun x => t * X x)).re at h₀
  unfold fits at h₁ h₂
  have hu : (∫ _ : E, (1:ℝ) ∂μ) = 1 := by simp
  rw [← h₀,← hu,← integral_sub (integrable_const _) hc]
  unfold lap
  rw [← integral_add h₁ h₂,← integral_mul_const]
  refine integral_mono ((integrable_const _).sub hc) ((h₁.add h₂).mul_const _) (fun x => ?_)
  have he : (phase (t * X x)).re = Real.cos (t * X x) := by
    rw [phase,mul_comm,Complex.exp_ofReal_mul_I_re]
  change 1 - (phase (t * X x)).re ≤ (Real.exp (2*X x) + Real.exp (-2*X x))*t^2
  rw [he]
  have ha := (le_mul_of_one_le_right (sq_nonneg (X x))
    (Real.one_le_exp (abs_nonneg _))).trans (exp_pay (X x))
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg t)
  nlinarith only [hb,Real.one_sub_sq_div_two_le_cos (x := t*X x)]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}

def observe (P : Plan N) (e : ℝ) (n : ℕ) (f : Test) :=
  ell (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f)

lemma observe_meas (P : Plan N) (e : ℝ) (n : ℕ) {f : Test} (hf : HasCompactSupport f) :
    Measurable (observe P e n f) := by
  obtain ⟨_,h⟩ := fU_tst (scalingDimension e) (inv_pos.mpr
    (pow_pos (zero_lt_one.trans P.L1) n)) hf
  exact h.meas

lemma observe_smul (P : Plan N) (e : ℝ) (n : ℕ) (f : Test) (t : ℝ) :
    observe P e n (t • f) = fun x => t * observe P e n f x := by
  funext x
  rw [observe,observe,ell,ell,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ * (_ * (t * f _)) = t * (_ * (_ * f _))
  ring

lemma level_eq (H : Ready W w e) (O : Orbit P e) (n j : ℕ) {f : Test} (hf : HasCompactSupport f) :
    finiteChar (H.volumeData O) (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f) j =
      fourier (law (H.volumeData O) j) (observe P e n f) := by
  obtain ⟨_,h⟩ := fU_tst (scalingDimension e) (inv_pos.mpr
    (pow_pos (zero_lt_one.trans P.L1) n)) hf
  exact char_eq _ _ h

/-- 先固定系数上界和支集，之后控制所有观测层 n；j 的门限可依赖 f,n。 -/
def Exponential (H : Ready W w e) (O : Orbit P e) :=
  ∀ R M : ℝ, 0 ≤ M → ∃ B ≥ (0:ℝ), ∀ n : ℕ, ∀ f : Test, BoundedTest R M f →
    ∀ᶠ j in atTop,
      let γ := law (H.volumeData O) j
      let x := observe P e n f
      fits γ x 2 ∧ fits γ x (-2) ∧ lap γ x 2 + lap γ x (-2) ≤ B

theorem Exponential.grid (h : Exponential H O) : GridQuadratic H O := by
  intro R M hM
  obtain ⟨B,hb,h⟩ := h R M hM
  refine ⟨B,hb,fun n f hf => Eventually.of_forall fun t => ?_⟩
  filter_upwards [h n f hf] with j hj
  have ht : HasCompactSupport (t • f : Test) := HasCompactSupport.smul_left (f := fun _ => t) hf.compact
  rw [level_eq H O n j ht,observe_smul]
  exact (quadratic (observe_meas P e n hf.compact) hj.1 hj.2.1 t).trans
    (mul_le_mul_of_nonneg_right hj.2.2 (sq_nonneg _))

end
end ConformalPhi4.Flow.FC.UV.Marked
