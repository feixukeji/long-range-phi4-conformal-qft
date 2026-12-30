/-
分数高斯测度的存在（续）：把 `𝒮(ℝ^d)` 映到频率空间，验证 `Minlos.GD` 的条件。
-/
import ConformalPhi4.FracGauss
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace FourierTransform ComplexConjugate

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel WeakConv Minlos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace FracGauss

/-- `f ↦ f̂`。 -/
noncomputable def FT (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) := (FourierTransform.fourierCLM ℝ 𝓢(E, ℂ)).comp (SchwartzMap.postcompCLM Complex.ofRealCLM)

lemma FT_apply (f : 𝓢(E, ℝ)) : FT E f = 𝓕 (toC f) := rfl

/-- 乘子 `W(k) = (1 + |k|²)^{d+1}`。 -/
noncomputable def Wt (k : E) : ℝ := (1 + ‖k‖ ^ 2) ^ ((Module.finrank ℝ E + 1 : ℕ) : ℝ)

lemma Wt_ge (k : E) : 1 ≤ Wt k := Real.one_le_rpow (by nlinarith [sq_nonneg ‖k‖]) (Nat.cast_nonneg _)

lemma Wt_pos (k : E) : 0 < Wt k := lt_of_lt_of_le one_pos (Wt_ge k)

lemma Wt_temp : (Wt : E → ℝ).HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow E _

lemma Wt_cont : Continuous (Wt : E → ℝ) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr (Nat.cast_nonneg _)

/-- `W⁻¹ ≤ C (1+|k|)^{-(d+1)}`。 -/
lemma Wt_inv (k : E) : (Wt k)⁻¹ ≤ 2 ^ (Module.finrank ℝ E + 1) * (1 + ‖k‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) := by
  have h0 : 0 < 1 + ‖k‖ := by positivity
  rw [Wt, Real.rpow_neg h0.le, Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) h0]
  nlinarith [sq_nonneg (‖k‖ - 1), norm_nonneg k]

/-- `𝒟 f = 𝓕⁻¹(W f̂)`。 -/
noncomputable def DD (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) := (FourierTransform.fourierInvCLM ℝ 𝓢(E, ℂ)).comp ((SchwartzMap.smulLeftCLM ℂ (Wt : E → ℝ)).comp (FT E))

lemma DD_ft (f : 𝓢(E, ℝ)) (k : E) : FT E f k = ((Wt k)⁻¹ : ℝ) * 𝓕 (DD E f) k := by
  have h1 : 𝓕 (DD E f) = SchwartzMap.smulLeftCLM ℂ (Wt : E → ℝ) (FT E f) := by
    show 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (Wt : E → ℝ) (FT E f))) = _
    exact FourierTransform.fourier_fourierInv_eq _
  rw [h1, SchwartzMap.smulLeftCLM_apply_apply Wt_temp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Wt_pos k).ne', Complex.ofReal_one, one_mul]

/-- 相位。 -/
noncomputable def chi (y k : E) : ℂ := Complex.exp (((-2 * Real.pi * ⟪y, k⟫ : ℝ) : ℂ) * Complex.I)

lemma chi_norm (y k : E) : ‖chi y k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma chi_cont : Continuous (Function.uncurry (chi : E → E → ℂ)) := by
  unfold chi Function.uncurry
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.inner continuous_snd))).mul continuous_const)

lemma DD_int (f : 𝓢(E, ℝ)) (k : E) : FT E f k = ∫ y, ((Wt k)⁻¹ : ℝ) * (chi y k * DD E f y) := by
  rw [DD_ft, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
  rfl

variable [Nontrivial E] {a : ℝ} (h0 : 0 ≤ a) (ha : a < Module.finrank ℝ E)

include h0 ha in
lemma v_mem (f : 𝓢(E, ℝ)) : MemLp (fun k => (om a k : ℂ) * FT E f k) 2 volume := by
  obtain ⟨C, -, m, h⟩ := op_decay (FT E) (Module.finrank ℝ E + 1)
  exact om_mem h0 ha (FT E f).continuous.aestronglyMeasurable (h f)

include h0 ha in
lemma u_mem (c : ℂ) (hc : ‖c‖ = 1) (y : E) : MemLp (fun k => (om a k : ℂ) * (((Wt k)⁻¹ : ℝ) * (c * chi y k))) 2 volume := by
  refine om_mem h0 ha (C := 2 ^ (Module.finrank ℝ E + 1)) ?_ fun k => ?_
  · have h1 : Continuous fun k : E => (Wt k)⁻¹ := Wt_cont.inv₀ fun k => (Wt_pos k).ne'
    have h2 : Continuous fun k : E => chi y k := chi_cont.comp (Continuous.prodMk_right y)
    exact ((Complex.continuous_ofReal.comp h1).mul (continuous_const.mul h2)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, hc, chi_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Wt_pos k))]
    exact Wt_inv k

/-- `f ↦ ω f̂`。 -/
noncomputable def vF : 𝓢(E, ℝ) →ₗ[ℝ] HF E where
  toFun f := (v_mem h0 ha f).toLp
  map_add' f g := by
    rw [← MemLp.toLp_add]; congr 1; funext k
    simp only [map_add, Pi.add_apply]
    show (om a k : ℂ) * (FT E f k + FT E g k) = _
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; congr 1; funext k
    simp only [map_smul, Pi.smul_apply]
    show (om a k : ℂ) * (c • FT E f k) = c • ((om a k : ℂ) * FT E f k)
    rw [Complex.real_smul, Complex.real_smul]; ring

/-- `‖v f‖² = ∫ |f̂|² (2π|k|)^{-a}`。 -/
lemma vF_sq (f : 𝓢(E, ℝ)) : ‖vF h0 ha f‖ ^ 2 = ∫ k : E, ‖FT E f k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-a) := by
  show ‖(v_mem h0 ha f).toLp‖ ^ 2 = _
  rw [norm_HF]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, om_sq, mul_comm]

/-- `u_c(y) = ω W⁻¹ c e^{-2πi⟨y,k⟩}`。 -/
noncomputable def uF (c : ℂ) (hc : ‖c‖ = 1) (y : E) : HF E := (u_mem h0 ha c hc y).toLp

/-- `‖u_c(y)‖²`，与 `y` 无关。 -/
noncomputable def cu (a : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  ∫ k : E, om a k ^ 2 * (Wt k)⁻¹ ^ 2

lemma uF_sq (c : ℂ) (hc : ‖c‖ = 1) (y : E) : ‖uF h0 ha c hc y‖ ^ 2 = cu a E := by
  rw [uF, norm_HF, cu]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only
  rw [norm_mul, norm_mul, norm_mul, hc, chi_norm, mul_one, mul_one, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- 频率空间的权 `conj(e) ω W⁻¹`。 -/
noncomputable def hh (a : ℝ) (e : HF E) (k : E) : ℂ := conj (e k) * ((om a k : ℂ) * ((Wt k)⁻¹ : ℝ))

lemma hh_meas (e : HF E) : StronglyMeasurable (hh a e) := by
  have h1 : StronglyMeasurable fun k => conj (e k) := Complex.continuous_conj.comp_stronglyMeasurable (Lp.stronglyMeasurable e)
  have h2 : Measurable fun k : E => ((om a k : ℂ) * ((Wt k)⁻¹ : ℝ)) :=
    (Complex.measurable_ofReal.comp (om_meas a)).mul (Complex.measurable_ofReal.comp (Wt_cont.measurable.inv))
  exact h1.mul h2.stronglyMeasurable

include h0 ha in
lemma hh_int (e : HF E) : Integrable (hh a e) volume := by
  have h1 : MemLp (fun k => conj (e k)) 2 volume := (Lp.memLp e).star
  have h2 : MemLp (fun k : E => ((om a k : ℂ) * ((Wt k)⁻¹ : ℝ))) 2 volume := by
    refine om_mem h0 ha (C := 2 ^ (Module.finrank ℝ E + 1)) ?_ fun k => ?_
    · exact (Complex.continuous_ofReal.comp (Wt_cont.inv₀ fun k => (Wt_pos k).ne')).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Wt_pos k))]; exact Wt_inv k
  exact h1.integrable_mul h2

lemma uF_inner (e : HF E) (c : ℂ) (hc : ‖c‖ = 1) (y : E) : ⟪e, uF h0 ha c hc y⟫ = ∫ k, (hh a e k * (c * chi y k)).re := by
  rw [uF, inner_HF]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [hh]; congr 1; ring

lemma uF_meas (e : HF E) (c : ℂ) (hc : ‖c‖ = 1) : Measurable fun y => ⟪e, uF h0 ha c hc y⟫ := by
  simp only [uF_inner]
  have h1 : StronglyMeasurable (Function.uncurry fun (y k : E) => (hh a e k * (c * chi y k)).re) :=
    Complex.continuous_re.comp_stronglyMeasurable (((hh_meas e).comp_measurable measurable_snd).mul (stronglyMeasurable_const.mul chi_cont.stronglyMeasurable))
  exact (h1.integral_prod_right).measurable

/-- **表示。** -/
lemma vF_rep (e : HF E) (f : 𝓢(E, ℝ)) : ⟪e, vF h0 ha f⟫ = ∫ y, (⟪e, uF h0 ha 1 norm_one y⟫ * (DD E f y).re + ⟪e, uF h0 ha Complex.I Complex.norm_I y⟫ * (DD E f y).im) := by
  have hi := hh_int h0 ha e
  have hD : Integrable (fun y => DD E f y) volume := (DD E f).integrable
  have hF : Integrable (fun p : E × E => hh a e p.1 * (chi p.2 p.1 * DD E f p.2)) (volume.prod volume) := by
    refine (hi.mul_prod hD).mono ?_ (ae_of_all _ fun p => ?_)
    · exact (((hh_meas e).comp_measurable measurable_fst).mul ((chi_cont.comp continuous_swap).stronglyMeasurable.mul ((DD E f).continuous.comp continuous_snd).stronglyMeasurable)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, chi_norm, one_mul]
  -- 左边
  have e1 : ⟪e, vF h0 ha f⟫ = ∫ k, ∫ y, (hh a e k * (chi y k * DD E f y)).re := by
    show ⟪e, (v_mem h0 ha f).toLp⟫ = _
    rw [inner_HF]
    refine integral_congr_ae ((hF.prod_right_ae).mono fun k hk => ?_)
    have hk' : Integrable (fun y => hh a e k * (chi y k * DD E f y)) volume := hk
    have e2 : conj (e k) * ((om a k : ℂ) * FT E f k) = ∫ y, hh a e k * (chi y k * DD E f y) := by
      rw [DD_int, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hh]; ring
    simp only [e2]
    exact (Complex.reCLM.integral_comp_comm hk').symm
  have hFr : Integrable (Function.uncurry fun (k y : E) => (hh a e k * (chi y k * DD E f y)).re) (volume.prod volume) := hF.re
  rw [e1, integral_integral_swap hFr]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hc : ∀ (c : ℂ), ‖c‖ = 1 → Integrable (fun k => (hh a e k * (c * chi y k)).re) volume := fun c hc => by
    have : Integrable (fun k => hh a e k * (c * chi y k)) volume := by
      refine hi.mono ((hh_meas e).mul (stronglyMeasurable_const.mul (chi_cont.comp (Continuous.prodMk_right y)).stronglyMeasurable)).aestronglyMeasurable (ae_of_all _ fun k => ?_)
      rw [norm_mul, norm_mul, hc, chi_norm, mul_one, mul_one]
    exact this.re
  simp only [uF_inner]
  rw [← integral_mul_const, ← integral_mul_const, ← integral_add ((hc 1 norm_one).mul_const _) ((hc Complex.I Complex.norm_I).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

/-- **分数高斯测度的数据。** -/
theorem exists_gd : ∃ G : GD E (HF E), G.v = vF h0 ha := by
  obtain ⟨C₁, hC₁, m₁, h1⟩ := op_decay (DD E) (Module.finrank ℝ E + 1)
  obtain ⟨C₂, hC₂, m₂, h2⟩ := op_decay (FT E) (Module.finrank ℝ E + 1)
  set r : ℝ := 2 * ((Module.finrank ℝ E + 1 : ℕ) : ℝ) with hr
  have hr' : (Module.finrank ℝ E : ℝ) < r := by rw [hr]; push_cast; linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]
  set I := ∫ k : E, om a k ^ 2 * (1 + ‖k‖) ^ (-r) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun k => by positivity
  set C := C₁ + C₂ * Real.sqrt I with hC
  have hC0 : 0 ≤ C := by positivity
  set m := max m₁ m₂ with hm
  have hP : ∀ f, 0 ≤ P E m f := fun f => apply_nonneg _ _
  have hcu : 0 ≤ cu a E := integral_nonneg fun k => by positivity
  have hv : ∀ f, ‖vF h0 ha f‖ ≤ C * P E m f := fun f => by
    have a1 : ‖vF h0 ha f‖ ^ 2 ≤ (C₂ * P E m f * Real.sqrt I) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI0, hI, ← integral_const_mul]
      show ‖(v_mem h0 ha f).toLp‖ ^ 2 ≤ _
      rw [norm_HF]
      refine integral_mono ((memLp_two_iff_integrable_sq_norm (v_mem h0 ha f).1).1 (v_mem h0 ha f)) ((om_int h0 ha hr').const_mul _) fun k => ?_
      have b1 : ‖FT E f k‖ ≤ C₂ * P E m f * (1 + ‖k‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) :=
        (h2 f k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P_mono (le_max_right _ _) f) hC₂) (by positivity))
      have b2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
      have b3 : ((1 + ‖k‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ^ 2 = (1 + ‖k‖) ^ (-r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; rw [hr]; push_cast; ring
      simp only
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine (mul_le_mul_of_nonneg_left b2 (sq_nonneg _)).trans (le_of_eq ?_)
      rw [mul_pow, b3]; ring
    have a2 : ‖vF h0 ha f‖ ≤ C₂ * P E m f * Real.sqrt I := le_of_sq_le_sq a1 (by have := hP f; positivity)
    have a3 : 0 ≤ C₁ * P E m f := mul_nonneg hC₁ (hP f)
    rw [hC, add_mul]; linarith
  have hD : ∀ f y, ‖DD E f y‖ ≤ C * P E m f * (1 + ‖y‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) := fun f y =>
    (h1 f y).trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right (by positivity)) (P_mono (le_max_left _ _) f) (apply_nonneg _ _) hC0) (by positivity))
  have hub : ∀ (c : ℂ) (hc : ‖c‖ = 1) y, ‖uF h0 ha c hc y‖ ≤ Real.sqrt (cu a E) := fun c hc y => by
    rw [← uF_sq h0 ha c hc y, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨{
    v := vF h0 ha
    C := C
    m := m
    v_bd := hv
    u₁ := uF h0 ha 1 norm_one
    u₂ := uF h0 ha Complex.I Complex.norm_I
    D₁ := fun f y => (DD E f y).re
    D₂ := fun f y => (DD E f y).im
    c₀ := Real.sqrt (cu a E)
    q := ((Module.finrank ℝ E + 1 : ℕ) : ℝ)
    hq := by push_cast; linarith
    C0 := hC0
    rep := vF_rep h0 ha
    um₁ := fun e => uF_meas h0 ha e _ _
    um₂ := fun e => uF_meas h0 ha e _ _
    ub₁ := hub _ _
    ub₂ := hub _ _
    Db₁ := fun f y => (Complex.abs_re_le_norm _).trans (hD f y)
    Db₂ := fun f y => (Complex.abs_im_le_norm _).trans (hD f y)
    Dm₁ := fun f => (Complex.continuous_re.comp (DD E f).continuous).measurable
    Dm₂ := fun f => (Complex.continuous_im.comp (DD E f).continuous).measurable }, rfl⟩

instance : TopologicalSpace.SeparableSpace (HF E) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 (volume : Measure E)) := Lp.SecondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- **分数高斯测度存在。** -/
theorem exists_fractional {Δ : ℝ} (h1 : 0 < Δ) (h2 : 2 * Δ ≤ Module.finrank ℝ E) : ∃ μ : Measure (Field E), IsFractionalGaussian Δ μ := by
  have h0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 2 * Δ := by linarith
  have ha : (Module.finrank ℝ E : ℝ) - 2 * Δ < Module.finrank ℝ E := by linarith
  obtain ⟨G, hG⟩ := exists_gd h0 ha
  obtain ⟨μ, h3, h4⟩ := G.exists_gauss
  refine ⟨μ, h3, fun f => ?_⟩
  have h5 := h4 f
  rw [hG, vF_sq] at h5
  simp only [mul_comm Complex.I]
  exact h5

end FracGauss

end ConformalPhi4
