import ConformalPhi4.BMSPotentialUpdate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! 附录 A：协方差幂差的带权上界与径向积分。 -/

namespace ConformalPhi4.BMS

open MeasureTheory Flow Flow.FC Tiling
open scoped ENNReal

variable {K₁ ε : ℝ} {σ L : ℕ}

private theorem scaled_cov_split (D : CovarianceData K₁ σ L ε) (hL : 0 < L) (x : E3) :
    (L : ℝ) ^ (2 * scalingDimension ε) * (D.C : E3 → ℝ) ((L : ℝ) • x) =
      (L : ℝ) ^ ((3 - ε) / 2) * (D.Γ : E3 → ℝ) ((L : ℝ) • x) + (D.Cp : E3 → ℝ) x := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [D.covariance_split, inv_smul_smul₀ hp.ne', mul_add, ← mul_assoc,
    ← Real.rpow_add hp, show 2 * scalingDimension ε + (-(3 - ε) / 2) = 0 by
      unfold scalingDimension; ring, Real.rpow_zero, one_mul,
    show 2 * scalingDimension ε = (3 - ε) / 2 by unfold scalingDimension; ring]

private theorem scaled_length (L : ℕ) (x : E3) :
    euclideanLength ((L : ℝ) • x) = (L : ℝ) * euclideanLength x := by
  change ‖(L : ℝ) • (WithLp.toLp 2 x : R3)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rfl

private theorem cov_zero_outside (D : CovarianceData K₁ σ L ε) (hL : 0 < L)
    (j : ℕ) {x : E3} (hx : 1 ≤ euclideanLength x) :
    covariancePower L (scalingDimension ε) D.cov j x = 0 := by
  have hΓ := D.support ((L : ℝ) • x) (by
    rw [scaled_length L]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hx)
  simp only [covariancePower, scaled_cov_split D hL, hΓ, mul_zero,
    zero_add, sub_self]

private theorem cov_unit (D : CovarianceData K₁ σ L ε) {x : E3} (hx : euclideanLength x ≤ 1) :
    |(D.C : E3 → ℝ) x| ≤ K₁ ∧ |(D.Cp : E3 → ℝ) x| ≤ K₁ := by
  simpa only [pa_zero] using D.shortDistance 0 (zeroIndex 2).property x hx

private noncomputable def covBound (K : ℝ) : ℝ := 2 * (2 * K + 1) ^ 3

private theorem covBound_pos (hK : 0 < K₁) : 0 < covBound K₁ := by
  unfold covBound
  positivity

/-- `t` 可取欧氏长度，也可取截断后的坐标上确界范数。 -/
private theorem cov_power_bound (D : CovarianceData K₁ σ L ε) (hK : 0 < K₁)
    (hL : 0 < L) (hε : 0 < ε) {j : ℕ} (hj : j ≤ 3) {x : E3}
    (hx : euclideanLength x < 1) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ max (L : ℝ)⁻¹ (euclideanLength x)) :
    |covariancePower L (scalingDimension ε) D.cov j x| ≤
      covBound K₁ * t ^ (-(3 / 2 : ℝ) * j) := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have h1 : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have ht1 : t ≤ 1 := ht'.trans (max_le (inv_le_one_of_one_le₀ h1) hx.le)
  have hr : 1 ≤ t ^ (-(3 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  have hCp : |(D.Cp : E3 → ℝ) x| ≤ K₁ * t ^ (-(3 / 2 : ℝ)) :=
    (cov_unit D hx.le).2.trans (le_mul_of_one_le_right hK.le hr)
  have hC : |(L : ℝ) ^ (2 * scalingDimension ε) * (D.C : E3 → ℝ) ((L : ℝ) • x)| ≤
      2 * K₁ * t ^ (-(3 / 2 : ℝ)) := by
    rcases le_total (euclideanLength x) (L : ℝ)⁻¹ with hi | ho
    · rw [max_eq_left hi] at ht'
      have hi' : euclideanLength ((L : ℝ) • x) ≤ 1 := by
        rw [scaled_length L]
        exact (mul_le_mul_of_nonneg_left hi hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
      have hs : (L : ℝ) ^ (2 * scalingDimension ε) ≤ t ^ (-(3 / 2 : ℝ)) := by
        calc
          _ ≤ (L : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1
            (by unfold scalingDimension; linarith)
          _ = (L : ℝ)⁻¹ ^ (-(3 / 2 : ℝ)) := by
            rw [Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv]
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht ht' (by norm_num)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _), mul_comm (2 * K₁)]
      exact mul_le_mul hs ((cov_unit D hi').1.trans (by linarith)) (abs_nonneg _)
        (Real.rpow_nonneg ht.le _)
    · rw [max_eq_right ho] at ht'
      have hrx := ht.trans_le ht'
      have hne : x ≠ 0 := by
        rintro rfl
        simp [euclideanLength] at hrx
      have hΓ := (D.scaledGamma x hne hx).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_ge hrx hx.le (by linarith : -(3 / 2 : ℝ) ≤ -(3 - ε) / 2)).trans
          (Real.rpow_le_rpow_of_nonpos ht ht' (by norm_num))) hK.le)
      rw [scaled_cov_split D hL, mul_assoc, two_mul]
      exact (abs_add_le _ _).trans (add_le_add hΓ hCp)
  have hb : 2 * K₁ * t ^ (-(3 / 2 : ℝ)) ≤ (2 * K₁ + 1) * t ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
  have hB : K₁ * t ^ (-(3 / 2 : ℝ)) ≤ (2 * K₁ + 1) * t ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
  unfold covariancePower CovarianceData.cov
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_pow]
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hC.trans hb) j)
    (pow_le_pow_left₀ (abs_nonneg _) (hCp.trans hB) j)).trans ?_
  rw [← two_mul, mul_pow, covBound, Real.rpow_mul_natCast ht.le, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * K₁ + 1) hj) (by positivity)) (by norm_num)

private noncomputable def covWeighted (D : CovarianceData K₁ σ L ε) (p : Fin 3) (x : R3) : ℂ :=
  ‖x‖ ^ kernelExponent p •
    (covariancePower L (scalingDimension ε) D.cov (p.val + 1) (WithLp.ofLp x) : ℂ)

private theorem covWeighted_reflect (D : CovarianceData K₁ σ L ε) (i p : Fin 3) (x : R3) :
    covWeighted D p (reflectCoord i x) = covWeighted D p x := by
  have he : (L : ℝ) • WithLp.ofLp (reflectCoord i x) =
      reflectE i ((L : ℝ) • WithLp.ofLp x) :=
    congrArg WithLp.ofLp (map_smul (reflectCoordIso i) (L : ℝ) x).symm
  rw [covWeighted, covWeighted, norm_reflectCoord, covariancePower, covariancePower, he]
  change _ • (((_ * (D.C : E3 → ℝ) _) ^ _ -
    (D.Cp : E3 → ℝ) (reflectE i (WithLp.ofLp x)) ^ _ : ℝ) : ℂ) = _
  rw [D.reflection_C, D.reflection_Cp]

private theorem covWeighted_bound (D : CovarianceData K₁ σ L ε) (hK : 0 < K₁)
    (hL : 0 < L) (hε : 0 < ε) (p : Fin 3) :
    ∀ᵐ x : R3, ‖covWeighted D p x‖ ≤ covBound K₁ := by
  have hne : ∀ᵐ x : R3 ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.2 (measure_singleton (0 : R3))
  filter_upwards [hne] with x hx
  have hx0 := norm_pos_iff.2 hx
  rw [covWeighted, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
  · refine (mul_le_mul_of_nonneg_left
      (cov_power_bound D hK hL hε (Nat.succ_le_of_lt p.isLt) (x := WithLp.ofLp x) hx1
        hx0 (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add hx0]
    apply mul_le_of_le_one_right (covBound_pos hK).le
    apply Real.rpow_le_one hx0.le hx1.le
    unfold kernelExponent
    push_cast
    linarith
  · rw [cov_zero_outside D hL _ (x := WithLp.ofLp x) hx1, abs_zero, mul_zero]
    exact (covBound_pos hK).le

/-- 附录 A，B5(ii)：三个核分量的加权本质上确界有一致上界。 -/
theorem covariance_v_bound (K₁ : ℝ) (hK : 0 < K₁) :
    ∃ Kᵥ : ℝ, 0 < Kᵥ ∧ ∀ {σ L : ℕ} {ε : ℝ}, 0 < L → 0 < ε → ε < 1 →
      ∀ D : CovarianceData K₁ σ L ε, ∃ v : WeightedKernels,
        CovarianceKernels L ε D.cov v ∧ v.kernelNorm ≤ Kᵥ := by
  refine ⟨covBound K₁, covBound_pos hK, ?_⟩
  intro σ L ε hL hε _ D
  have hm (p : Fin 3) : MemLp (covWeighted D p) ∞ volume := by
    apply memLp_top_of_bound _ _ (covWeighted_bound D hK hL hε p)
    have hc : Continuous (covariancePower L (scalingDimension ε) D.cov (p.val + 1)) :=
      ((continuous_const.mul ((sm_cont D.C).comp (continuous_const_smul _))).pow _).sub
        ((sm_cont D.Cp).pow _)
    exact ((measurable_norm.pow_const (kernelExponent p)).smul
      (Complex.continuous_ofReal.comp (hc.comp (PiLp.continuous_ofLp 2 _))).measurable).aestronglyMeasurable
  let v : WeightedKernels :=
    { data := fun p => (hm p).toLp (covWeighted D p)
      supported := fun p => by
        filter_upwards [(hm p).coeFn_toLp] with x hx hx1
        rw [hx, covWeighted, cov_zero_outside D hL _ (x := WithLp.ofLp x) hx1,
          Complex.ofReal_zero, smul_zero]
      symmetric := fun i p => by
        have h := (hm p).coeFn_toLp
        refine ((reflectCoord_qmp i).ae_eq h).trans (Filter.EventuallyEq.trans ?_ h.symm)
        exact Filter.Eventually.of_forall (covWeighted_reflect D i p) }
  refine ⟨v, ?_, ?_⟩
  · intro p
    have hne : ∀ᵐ x : R3 ∂volume, x ≠ 0 :=
      compl_mem_ae_iff.2 (measure_singleton (0 : R3))
    filter_upwards [hne, (v.weight_rep p).trans ((hm p).coeFn_toLp)] with x hx he
    exact smul_right_injective ℂ (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) (kernelExponent p)).ne' he
  · apply ciSup_le
    intro p
    change ‖(hm p).toLp (covWeighted D p)‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    exact ENNReal.toReal_le_of_le_ofReal (covBound_pos hK).le
      (eLpNormEssSup_le_of_ae_bound (covWeighted_bound D hK hL hε p))

open Set

/-- 在坐标空间 `E3` 中用上确界范数作径向积分，角向因子由单位球体积给出。 -/
private theorem cov_radial (f : ℝ → ℝ) :
    (∫ x in Metric.closedBall (0 : E3) 1, f ‖x‖) =
      (3 * volume.real (Metric.ball (0 : E3) 1)) * ∫ r in (0 : ℝ)..1, r ^ 2 * f r := by
  have h : (Metric.closedBall (0 : E3) 1).indicator (fun x => f ‖x‖) =
      fun x : E3 => (Iic 1).indicator f ‖x‖ := by
    funext x
    simp [indicator, Metric.mem_closedBall, dist_zero_right]
  rw [← integral_indicator measurableSet_closedBall, h,
    integral_fun_norm_addHaar volume ((Iic 1).indicator f),
    show Module.finrank ℝ E3 = 3 by simp, nsmul_eq_mul, smul_eq_mul,
    intervalIntegral.integral_of_le zero_le_one, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  simp only [Nat.cast_ofNat, Nat.reduceSub, smul_eq_mul, indicator_mul_right, mul_assoc]

private theorem cov_cut_continuous {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Continuous (fun r : ℝ => (max a r) ^ q) :=
  (continuous_const.max continuous_id').rpow_const fun r =>
    Or.inl (ha.trans_le (le_max_left a r)).ne'

/-- 在半径 `a` 处分开；内球包括原点，外壳的下端严格为正。 -/
private theorem cov_radial_split {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (q : ℝ) :
    (∫ r in (0 : ℝ)..1, r ^ 2 * (max a r) ^ q) =
      a ^ (3 + q) / 3 + ∫ r in a..1, r ^ (2 + q) := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * (max a r) ^ q) :=
    (continuous_id'.pow 2).mul (cov_cut_continuous ha q)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a 1)]
  congr 1
  · calc
      _ = ∫ r in (0 : ℝ)..a, r ^ 2 * a ^ q := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ha.le] at hr
        simp only [max_eq_left hr.2]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_pow, Real.rpow_add ha]
        norm_num
        ring
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ha1] at hr
    simp only [max_eq_right hr.1, Real.rpow_add (ha.trans_le hr.1), Real.rpow_two]

private noncomputable def covFactor (K : ℝ) : ℝ :=
  covBound K * (3 * volume.real (Metric.ball (0 : E3) 1))

private theorem covFactor_pos (hK : 0 < K₁) : 0 < covFactor K₁ :=
  mul_pos (covBound_pos hK) (mul_pos (by norm_num)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E3) zero_lt_one).ne'
      measure_ball_ne_top))

private theorem cov_integral_bound (D : CovarianceData K₁ σ L ε) (hK : 0 < K₁)
    (hL : 0 < L) (hε : 0 < ε) {j : ℕ} (hj : j ≤ 3) :
    |∫ x, covariancePower L (scalingDimension ε) D.cov j x| ≤ covFactor K₁ *
      (∫ r in (0 : ℝ)..1, r ^ 2 * (max (L : ℝ)⁻¹ r) ^ (-(3 / 2 : ℝ) * j)) := by
  let k := covariancePower L (scalingDimension ε) D.cov j
  let f := fun r : ℝ => (max (L : ℝ)⁻¹ r) ^ (-(3 / 2 : ℝ) * j)
  have hp : 0 < (L : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hL)
  have hc : Continuous f := cov_cut_continuous hp _
  have hs : ∀ x : E3, x ∉ Metric.closedBall 0 1 → ‖k x‖ = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [show k x = 0 from covariancePower_zero_of_norm D hL j hx.le, norm_zero]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm k).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ x in Metric.closedBall (0 : E3) 1, covBound K₁ * f ‖x‖ := by
      refine setIntegral_mono_on (covariancePower_integrable D hL j).norm.integrableOn
        ((continuous_const.mul (hc.comp continuous_norm)).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)) measurableSet_closedBall ?_
      intro x _
      rw [Real.norm_eq_abs]
      have ht := hp.trans_le (le_max_left (L : ℝ)⁻¹ ‖x‖)
      rcases lt_or_ge (euclideanLength x) 1 with hx | hx
      · have hn : ‖x‖ ≤ euclideanLength x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : R3) i)
        exact cov_power_bound D hK hL hε hj hx ht (max_le_max le_rfl hn)
      · rw [show k x = 0 from cov_zero_outside D hL j hx, abs_zero]
        exact mul_nonneg (covBound_pos hK).le (Real.rpow_nonneg ht.le _)
    _ = _ := by
      rw [integral_const_mul, cov_radial f, covFactor, ← mul_assoc]

private theorem cov_radial_two {l : ℝ} (hl : 3 ≤ l) :
    (∫ r in (0 : ℝ)..1, r ^ 2 * (max l⁻¹ r) ^ (-(3 / 2 : ℝ) * (2 : ℕ))) ≤
      2 * Real.log l := by
  have hp : 0 < l := by linarith
  have h1 : 1 ≤ l := by linarith
  have ha := inv_pos.mpr hp
  have hl' : 1 / 3 ≤ Real.log l := by
    have hi : l⁻¹ ≤ (3 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hl
    linarith [Real.one_sub_inv_le_log_of_pos hp]
  rw [cov_radial_split ha (inv_le_one_of_one_le₀ h1),
    show 3 + -(3 / 2 : ℝ) * (2 : ℕ) = 0 by norm_num, Real.rpow_zero,
    show 2 + -(3 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num]
  simp_rw [Real.rpow_neg_one]
  rw [integral_inv_of_pos ha zero_lt_one, one_div l⁻¹, inv_inv]
  linarith

private theorem cov_radial_three {l : ℝ} (hl : 1 ≤ l) :
    (∫ r in (0 : ℝ)..1, r ^ 2 * (max l⁻¹ r) ^ (-(3 / 2 : ℝ) * (3 : ℕ))) ≤
      l ^ (3 / 2 : ℝ) := by
  have hp := zero_lt_one.trans_le hl
  have ha := inv_pos.mpr hp
  have hz : (0 : ℝ) ∉ uIcc l⁻¹ 1 := notMem_uIcc_of_lt ha zero_lt_one
  rw [cov_radial_split ha (inv_le_one_of_one_le₀ hl),
    integral_rpow (Or.inr ⟨by norm_num, hz⟩), Real.one_rpow,
    show 3 + -(3 / 2 : ℝ) * (3 : ℕ) = -(3 / 2 : ℝ) by norm_num,
    show 2 + -(3 / 2 : ℝ) * (3 : ℕ) + 1 = -(3 / 2 : ℝ) by norm_num,
    Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv]
  linarith

/-- 附录 A：二次、三次幂差积分的常数可同时在选取 `L` 之前确定。 -/
theorem covariance_ab_bound (K₁ : ℝ) (hK : 0 < K₁) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {σ L : ℕ} {ε : ℝ}, 3 ≤ L → 0 < ε → ε < 1 →
      ∀ D : CovarianceData K₁ σ L ε,
        |36 * ∫ y, covariancePower L (scalingDimension ε) D.cov 2 y| ≤ K₀ * Real.log L ∧
        |48 * ∫ y, covariancePower L (scalingDimension ε) D.cov 3 y| ≤
          K₀ * (L : ℝ) ^ (3 / 2 : ℝ) := by
  have hF := covFactor_pos hK
  refine ⟨72 * covFactor K₁, by positivity, ?_⟩
  intro σ L ε hL hε _ D
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < L := by omega
  constructor
  · have h := (cov_integral_bound D hK hp hε (by decide : 2 ≤ 3)).trans
      (mul_le_mul_of_nonneg_left (cov_radial_two hL') hF.le)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 36)).trans_eq ?_
    ring
  · have h := (cov_integral_bound D hK hp hε (le_refl 3)).trans
      (mul_le_mul_of_nonneg_left (cov_radial_three (by linarith : 1 ≤ (L : ℝ))) hF.le)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48), mul_assoc]
    exact mul_le_mul (by norm_num) h (abs_nonneg _) (by norm_num)

end ConformalPhi4.BMS
