/-
协方差的尺度分解（续）：对 `τ` 积分。
-/
import ConformalPhi4.FourCov

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace FourierTransform

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open FracGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace FourCov

/-- 径向的剖面 `Γ(s) = |Ĝ(s e)|²`。 -/
noncomputable def prf (G : 𝓢(E, ℝ)) (e : E) (s : ℝ) : ℝ := ‖FT E G (s • e)‖ ^ 2

lemma prf_nonneg (G : 𝓢(E, ℝ)) (e : E) (s : ℝ) : 0 ≤ prf G e s := by unfold prf; positivity

lemma prf_cont (G : 𝓢(E, ℝ)) (e : E) : Continuous (prf G e) :=
  (((FT E G).continuous.comp (continuous_id.smul continuous_const)).norm).pow 2

/-- `∫_0^∞ s^{q} Γ(s) ds` 收敛（`q > -1`）。 -/
lemma prf_int (G : 𝓢(E, ℝ)) {e : E} (he : ‖e‖ = 1) {q : ℝ} (hq : -1 < q) : IntegrableOn (fun s : ℝ => s ^ q * prf G e s) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hm : AEStronglyMeasurable (fun s : ℝ => s ^ q * prf G e s) volume := ((measurable_id.pow_const q).mul (prf_cont G e).measurable).aestronglyMeasurable
  obtain ⟨N, hN⟩ := exists_nat_gt (q + 1)
  obtain ⟨C, hC, m, h1⟩ := op_decay (FT E) N
  set K := C * SchwartzSep.P E m G with hK
  have hK0 : 0 ≤ K := mul_nonneg hC (apply_nonneg _ _)
  have h2 : ∀ s : ℝ, 0 ≤ s → prf G e s ≤ K ^ 2 * (1 + s) ^ (-(2 * (N : ℝ))) := fun s hs => by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1 G (s • e)) 2
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow, ← Real.rpow_natCast (_ ^ _ : ℝ) 2, ← Real.rpow_mul (by positivity)] at h3
    refine h3.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h3 : IntegrableOn (fun s : ℝ => K ^ 2 * s ^ q) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hq)
    refine h3.mono' hm.restrict ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_))
    have hs0 : 0 < s := hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (prf_nonneg _ _ _)), mul_comm]
    refine mul_le_mul_of_nonneg_right ((h2 s hs0.le).trans (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)))) (by positivity)
  · have h3 : IntegrableOn (fun s : ℝ => K ^ 2 * s ^ (q - 2 * N)) (Ioi 1) := by
      refine Integrable.const_mul ?_ _
      exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h3.mono' hm.restrict ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
    have hs0 : 0 < s := one_pos.trans hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (prf_nonneg _ _ _))]
    calc s ^ q * prf G e s ≤ s ^ q * (K ^ 2 * s ^ (-(2 * (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ((h2 s hs0.le).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hs0]; ring

/-- 归一化常数 `κ_G = (2π)^{a} ∫_0^∞ s^{a-1} Γ(s) ds`，`a = d - 2Δ`。 -/
noncomputable def kap (a : ℝ) (G : 𝓢(E, ℝ)) (e : E) : ℝ := (2 * Real.pi) ^ a * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * prf G e s

lemma kap_nonneg (a : ℝ) (G : 𝓢(E, ℝ)) (e : E) : 0 ≤ kap a G e :=
  mul_nonneg (by have := Real.pi_pos; positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (prf_nonneg _ _ _))

/-- 径向的函数的 Fourier 变换是径向的。 -/
lemma ft_rad {G : 𝓢(E, ℝ)} (hG : ∀ (A : E ≃ₗᵢ[ℝ] E) x, G (A x) = G x) {k k' : E} (h : ‖k‖ = ‖k'‖) : FT E G k = FT E G k' := by
  set A : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (k - k'))ᗮ.reflection
  have h1 : A k = k' := Submodule.reflection_sub h
  have h2 := Real.fourier_comp_linearIsometry A (toC G : E → ℂ) k
  have h3 : (toC G : E → ℂ) ∘ A = toC G := funext fun x => congrArg Complex.ofReal (hG A x)
  rw [h3, h1] at h2
  exact h2

/-- 对 `τ` 的积分。 -/
lemma tau_int {a : ℝ} (ha : 0 < a) {G : 𝓢(E, ℝ)} (hG : ∀ (A : E ≃ₗᵢ[ℝ] E) x, G (A x) = G x) {e : E} (he : ‖e‖ = 1) {k : E} (hk : k ≠ 0) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1) * ‖FT E G (τ • k)‖ ^ 2) = ENNReal.ofReal ((2 * Real.pi * ‖k‖) ^ (-a) * kap a G e) := by
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hpi := Real.pi_pos
  have h1 := prf_int G he (q := a - 1) (by linarith)
  set Φ : ℝ → ℝ := fun s => s ^ (a - 1) * prf G e s with hΦ
  have e1 : ∀ τ ∈ Ioi (0 : ℝ), τ ^ (a - 1) * ‖FT E G (τ • k)‖ ^ 2 = ‖k‖ ^ (1 - a) * Φ (‖k‖ * τ) := fun τ hτ => by
    have hτ0 : 0 < τ := hτ
    have e2 : FT E G (τ • k) = FT E G ((‖k‖ * τ) • e) := ft_rad hG (by rw [norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ0, abs_of_pos (by positivity)]; ring)
    rw [hΦ]; simp only [prf]
    rw [e2, Real.mul_rpow hk0.le hτ0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hk0]
    rw [show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have i1 : IntegrableOn (fun τ => ‖k‖ ^ (1 - a) * Φ (‖k‖ * τ)) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    have := (integrableOn_Ioi_comp_mul_left_iff Φ 0 hk0).2 (by rwa [mul_zero])
    exact this
  rw [setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => by rw [e1 τ hτ], ← ofReal_integral_eq_lintegral_ofReal i1
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => by
      have hτ0 : (0 : ℝ) < τ := hτ
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (prf_nonneg _ _ _))))]
  congr 1
  rw [integral_const_mul, integral_comp_mul_left_Ioi Φ 0 hk0, mul_zero, smul_eq_mul, kap, Real.mul_rpow (by positivity) hk0.le]
  have e3 : ‖k‖ ^ (1 - a) * ‖k‖⁻¹ = ‖k‖ ^ (-a) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hk0]; congr 1; ring
  have e4 : (2 * Real.pi) ^ (-a) * (2 * Real.pi) ^ a = 1 := by rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  rw [← mul_assoc, e3]
  calc _ = ((2 * Real.pi) ^ (-a) * (2 * Real.pi) ^ a) * (‖k‖ ^ (-a) * ∫ s in Ioi (0 : ℝ), Φ s) := by rw [e4, one_mul]
    _ = _ := by ring

variable [Nontrivial E]

/-- **协方差的尺度分解。** `∫_0^∞ dτ τ^{a-1-2d} ‖h ⋆ G_τ‖² = κ_G ∫ |ĥ|² (2π|k|)^{-a}`。 -/
theorem cov_split {a : ℝ} (ha : 0 < a) (ha' : a < Module.finrank ℝ E) (h : 𝓢(E, ℝ)) {G : 𝓢(E, ℝ)} (hG : ∀ (A : E ≃ₗᵢ[ℝ] E) x, G (A x) = G x) {e : E} (he : ‖e‖ = 1) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1 - 2 * Module.finrank ℝ E)) * ∫⁻ z, ENNReal.ofReal (cvv τ h G z ^ 2) =
      ENNReal.ofReal (kap a G e * ∫ k : E, ‖FT E h k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-a)) := by
  have hpi := Real.pi_pos
  have hev : ∀ x, G (-x) = G x := fun x => hG (LinearIsometryEquiv.neg ℝ) x
  have e1 : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1 - 2 * Module.finrank ℝ E)) * ∫⁻ z, ENNReal.ofReal (cvv τ h G z ^ 2) =
      ∫⁻ k, ENNReal.ofReal (‖FT E h k‖ ^ 2) * ENNReal.ofReal (τ ^ (a - 1) * ‖FT E G (τ • k)‖ ^ 2) := fun τ hτ => by
    have hτ0 : 0 < τ := hτ
    obtain ⟨h1, h2⟩ := cvv_sq hτ0 h G hev
    have i1 : Integrable fun k => ‖FT E h k‖ ^ 2 * (τ ^ (2 * Module.finrank ℝ E) * ‖FT E G (τ • k)‖ ^ 2) := by
      by_contra hn
      have h3 := integral_undef hn
      rw [h1] at h3
      -- 有界连续乘可积
      apply hn
      have j1 : Integrable fun k => ‖FT E h k‖ ^ 2 := (memLp_two_iff_integrable_sq_norm (FT E h).continuous.aestronglyMeasurable).1 ((FT E h).memLp 2)
      obtain ⟨C, hC, m, hd⟩ := op_decay (FT E) 0
      refine (j1.mul_const (τ ^ (2 * Module.finrank ℝ E) * (C * SchwartzSep.P E m G) ^ 2)).mono' ?_ (ae_of_all _ fun k => ?_)
      · exact ((((FT E h).continuous.norm).pow 2).mul (continuous_const.mul ((((FT E G).continuous.comp (continuous_const_smul τ)).norm).pow 2))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h4 := hd G (τ • k)
        rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h4
        have := pow_le_pow_left₀ (norm_nonneg _) h4 2
        gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun z => sq_nonneg _), ← h1, ← ENNReal.ofReal_mul (by positivity), ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (i1.const_mul _) (ae_of_all _ fun k => by positivity)]
    refine lintegral_congr fun k => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e5 : τ ^ (a - 1 - 2 * Module.finrank ℝ E) * τ ^ (2 * Module.finrank ℝ E) = τ ^ (a - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hτ0]; congr 1; push_cast; ring
    calc _ = ‖FT E h k‖ ^ 2 * ((τ ^ (a - 1 - 2 * Module.finrank ℝ E) * τ ^ (2 * Module.finrank ℝ E)) * ‖FT E G (τ • k)‖ ^ 2) := by ring
      _ = _ := by rw [e5]
  rw [setLIntegral_congr_fun measurableSet_Ioi e1]
  have hj : Measurable (Function.uncurry fun (τ : ℝ) (k : E) => ENNReal.ofReal (‖FT E h k‖ ^ 2) * ENNReal.ofReal (τ ^ (a - 1) * ‖FT E G (τ • k)‖ ^ 2)) := by
    have m1 : Measurable fun p : ℝ × E => ‖FT E h p.2‖ ^ 2 := ((((FT E h).continuous.comp continuous_snd).norm).pow 2).measurable
    have m2 : Measurable fun p : ℝ × E => ‖FT E G (p.1 • p.2)‖ ^ 2 := ((((FT E G).continuous.comp (continuous_fst.smul continuous_snd)).norm).pow 2).measurable
    exact m1.ennreal_ofReal.mul ((measurable_fst.pow_const _).mul m2).ennreal_ofReal
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have e2 : ∀ᵐ k : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (‖FT E h k‖ ^ 2) * ENNReal.ofReal (τ ^ (a - 1) * ‖FT E G (τ • k)‖ ^ 2) =
      ENNReal.ofReal (kap a G e * (‖FT E h k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-a))) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with k hk
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tau_int ha hG he hk, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [lintegral_congr_ae e2, ← integral_const_mul]
  have i2 : Integrable fun k : E => ‖FT E h k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-a) := by
    have := (memLp_two_iff_integrable_sq_norm (v_mem ha.le ha' h).1).1 (v_mem ha.le ha' h)
    refine this.congr (ae_of_all _ fun k => ?_)
    beta_reduce
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, om_sq, mul_comm]
  exact (ofReal_integral_eq_lintegral_ofReal (i2.const_mul _) (ae_of_all _ fun k => mul_nonneg (kap_nonneg _ _ _) (by positivity))).symm

end FourCov

end ConformalPhi4
