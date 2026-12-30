/-
分数高斯测度：协方差为 `C_{-∞}` 的中心高斯测度在 `𝒮'(ℝ^d)` 上存在。
-/
import ConformalPhi4.Minlos
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace FourierTransform ComplexConjugate

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel WeakConv Minlos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace FracGauss

/-! ### 连续线性算子的点值界 -/

lemma op_decay (A : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ)) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ f y, ‖A f y‖ ≤ C * P E m f * (1 + ‖y‖) ^ (-(N : ℝ)) := by
  set q : Seminorm ℝ 𝓢(E, ℂ) := (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℝ E ℂ) with hq
  have hqc : Continuous q := Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℝ E ℂ).continuous_seminorm i
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E ℝ) (q.comp A.toLinearMap) (hqc.comp A.continuous)
  set m := s.sup (fun q => max q.1 q.2) with hm
  refine ⟨2 ^ N * C, by positivity, m, fun f y => ?_⟩
  have h2 : s.sup (schwartzSeminormFamily ℝ E ℝ) ≤ P E m := by
    refine Finset.sup_mono fun q hq => ?_
    have h3 : max q.1 q.2 ≤ m := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have := le_max_left q.1 q.2; have := le_max_right q.1 q.2
    omega
  have h4 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl (A f) y
  rw [norm_iteratedFDeriv_zero] at h4
  have h5 : q (A f) ≤ C * P E m f := (h f).trans (mul_le_mul_of_nonneg_left (h2 f) C.2)
  have h0 : 0 < (1 + ‖y‖) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h0, mul_comm]
  refine h4.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-! ### 权 -/

/-- `ω(k) = (2π|k|)^{-a/2}`。 -/
noncomputable def om (a : ℝ) (k : E) : ℝ := (2 * Real.pi * ‖k‖) ^ (-(a / 2))

lemma om_nonneg (a : ℝ) (k : E) : 0 ≤ om a k := Real.rpow_nonneg (by have := Real.pi_pos; positivity) _

lemma om_sq (a : ℝ) (k : E) : om a k ^ 2 = (2 * Real.pi * ‖k‖) ^ (-a) := by
  have h : 0 ≤ 2 * Real.pi * ‖k‖ := by have := Real.pi_pos; positivity
  rw [om, ← Real.rpow_natCast, ← Real.rpow_mul h]; congr 1; push_cast; ring

lemma om_meas (a : ℝ) : Measurable (om a : E → ℝ) := (measurable_norm.const_mul _).pow_const _

/-- `ω² (1+|k|)^{-r}` 可积。 -/
lemma om_int [Nontrivial E] {a r : ℝ} (h0 : 0 ≤ a) (ha : a < Module.finrank ℝ E) (hr : (Module.finrank ℝ E : ℝ) < r) :
    Integrable fun k : E => om a k ^ 2 * (1 + ‖k‖) ^ (-r) := by
  have hpi := Real.pi_pos
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have i1 : Integrable ((Metric.ball (0 : E) 1).indicator fun k : E => (2 * Real.pi * ‖k‖) ^ (-a)) := by
    rw [integrable_indicator_iff measurableSet_ball, MeasureTheory.integrableOn_fun_norm_addHaar volume (f := fun t => (2 * Real.pi * t) ^ (-a))]
    have h1 : IntegrableOn (fun y : ℝ => (2 * Real.pi) ^ (-a) * y ^ ((Module.finrank ℝ E : ℝ) - 1 - a)) (Ioo 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : 0 < y := hy.1
    simp only [smul_eq_mul]
    rw [Real.mul_rpow (by positivity) hy0.le, show ((Module.finrank ℝ E : ℝ) - 1 - a) = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + -a by push_cast [Nat.cast_sub hd]; ring, Real.rpow_add hy0, Real.rpow_natCast]
    ring
  refine (i1.add (integrable_one_add_norm hr)).mono' (((om_meas a).pow_const 2).mul ((measurable_norm.const_add 1).pow_const _)).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  have h1 : 0 ≤ om a k ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 + ‖k‖) ^ (-r) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2), om_sq]
  show _ ≤ (Metric.ball (0 : E) 1).indicator (fun k : E => (2 * Real.pi * ‖k‖) ^ (-a)) k + (1 + ‖k‖) ^ (-r)
  have h3 : 0 ≤ (2 * Real.pi * ‖k‖) ^ (-a) := by positivity
  by_cases hk : k ∈ Metric.ball (0 : E) 1
  · rw [indicator_of_mem hk]
    have : (1 + ‖k‖) ^ (-r) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg k]) (by linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)])
    have := mul_le_mul_of_nonneg_left this h3
    linarith
  · rw [indicator_of_notMem hk, zero_add]
    rw [mem_ball_zero_iff, not_lt] at hk
    have h5 : (2 * Real.pi * ‖k‖) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by linarith)
    exact mul_le_of_le_one_left h2 h5

/-- 平方可积的判据。 -/
lemma om_mem [Nontrivial E] {a : ℝ} (h0 : 0 ≤ a) (ha : a < Module.finrank ℝ E) {g : E → ℂ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ k, ‖g k‖ ≤ C * (1 + ‖k‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) : MemLp (fun k => (om a k : ℂ) * g k) 2 volume := by
  have hm : AEStronglyMeasurable (fun k => (om a k : ℂ) * g k) volume := (Complex.measurable_ofReal.comp (om_meas a)).aestronglyMeasurable.mul hg
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hr : (Module.finrank ℝ E : ℝ) < 2 * ((Module.finrank ℝ E + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]
  refine ((om_int h0 ha hr).const_mul (C ^ 2)).mono' (hm.norm.pow 2) (ae_of_all _ fun k => ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq ?_)
  have h2 : ((1 + ‖k‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ^ 2 = (1 + ‖k‖) ^ (-(2 * ((Module.finrank ℝ E + 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  rw [mul_pow, h2]; ring

/-! ### `L²(ℝ^d; ℂ)` 作为实 Hilbert 空间 -/

/-- 频率空间。 -/
noncomputable abbrev HF (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] := Lp ℂ 2 (volume : Measure E)

lemma inner_HF (e : HF E) {g : E → ℂ} (hg : MemLp g 2 volume) : ⟪e, hg.toLp⟫ = ∫ k, (conj (e k) * g k).re := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hg.coeFn_toLp).mono fun k hk => ?_)
  simp only [hk]; rw [Complex.inner, mul_comm]

lemma norm_HF {g : E → ℂ} (hg : MemLp g 2 volume) : ‖hg.toLp‖ ^ 2 = ∫ k, ‖g k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((hg.coeFn_toLp).mono fun k hk => ?_)
  simp only [hk]; exact real_inner_self_eq_norm_sq _

end FracGauss

end ConformalPhi4
