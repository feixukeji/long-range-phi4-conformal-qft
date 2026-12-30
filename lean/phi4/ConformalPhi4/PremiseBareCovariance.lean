import ConformalPhi4.PremiseCovarianceModel

/-! Identification of the zeroth Wick covariance as the ultraviolet smoothing of C₋∞. -/

open MeasureTheory Set

namespace ConformalPhi4.Flow.FC

/-- The full unsmoothed covariance, written as a scale integral of the reference shell. -/
noncomputable def fullUnsmoothedCovariance (D : CD) (x : E3) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), τ ^ (-(2 * D.Δ) - 1) * Cov141.cv volume D.g (τ⁻¹ • x)

private theorem full_noiseCovariance_integral (D : CD) (L : ℕ) (x : E3) :
    noiseCovariance D L 0 x = ∫ τ in Ioi (0 : ℝ), ∫ y : E3,
      (D.S τ : E3 → ℝ) (x - y) * (D.S τ : E3 → ℝ) (-y) := by
  let f : ℝ × E3 → ℝ := fun p => D.kS [] x p * D.kS [] 0 p
  have hf : IntegrableOn f (Ioi (0 : ℝ) ×ˢ (univ : Set E3)) :=
    ((D.kS_mem [] x).integrable_mul (D.kS_mem [] 0)).integrableOn
  simp only [noiseCovariance, covarianceLower, pow_zero, Real.one_rpow, one_mul, one_smul]
  change (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set E3), f p) = _
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod f hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  simp [f, CD.kS, show 0 < τ from hτ]

private theorem bounded_compact_cov (u : E3 → ℝ) (hu : Continuous u)
    {R : ℝ} (hs : ∀ z, R < ‖z‖ → u z = 0) : ∃ M ≥ 0, ∀ z, |u z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · exact (hM z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)
  · rw [hs z (lt_of_not_ge hz), abs_zero]
    exact le_max_right _ _

/-- The actual zeroth covariance is C₋∞ convolved with the ultraviolet autocorrelation. -/
theorem noiseCovariance_zero_eq_sm (D : CD) (L : ℕ) (x : E3) :
    noiseCovariance D L 0 x = Cov141.sm volume (Cov141.cv volume D.ρ) 1 (fullUnsmoothedCovariance D) x := by
  let u := Cov141.cv volume (D.g : E3 → ℝ)
  let w := Cov141.cv volume (D.ρ : E3 → ℝ)
  let p := 2 * D.Δ
  have hgs : ∀ z, (1 / 4 : ℝ) < ‖z‖ → (D.g : E3 → ℝ) z = 0 := D.gs
  have hρs : ∀ z, (1 / 4 : ℝ) < ‖z‖ → (D.ρ : E3 → ℝ) z = 0 :=
    fun z hz => D.ρs z (lt_trans (by norm_num) hz)
  have hus : ∀ z, (1 / 2 : ℝ) < ‖z‖ → u z = 0 := by
    intro z hz
    rw [show u = Cov141.sm volume D.g 1 D.g from Cov141.cv_eq_sm]
    exact Cov141.sm_supp hgs hgs 1 (by norm_num; linarith)
  have hws : ∀ z, (1 / 2 : ℝ) < ‖z‖ → w z = 0 := by
    intro z hz
    rw [show w = Cov141.sm volume D.ρ 1 D.ρ from Cov141.cv_eq_sm]
    exact Cov141.sm_supp hρs hρs 1 (by norm_num; linarith)
  have hu : Continuous u := Cov141.cv_cont (sm_cont _) hgs
  have hw : Continuous w := Cov141.cv_cont (sm_cont _) hρs
  obtain ⟨U, hU0, hU⟩ := bounded_compact_cov u hu hus
  obtain ⟨W, hW0, hW⟩ := bounded_compact_cov w hw hws
  have huI : Integrable (fun y => |u y|) := Cov141.cs_int hu.abs (fun y hy => by rw [hus y hy, abs_zero])
  have hwI : Integrable (fun y => |w y|) := Cov141.cs_int hw.abs (fun y hy => by rw [hws y hy, abs_zero])
  let F (τ : ℝ) (y : E3) := τ ^ (-p - 1) * (w y * u (τ⁻¹ • (x - y)))
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hF : Measurable (fun q : ℝ × E3 => F q.1 q.2) := by unfold F; fun_prop
  let b₁ := W * ∫ y, |u y|
  let b₂ := U * ∫ y, |w y|
  let m := (Ioc (0 : ℝ) 1).indicator (fun τ => b₁ * τ ^ (2 - p)) +
    (Ioi (1 : ℝ)).indicator (fun τ => b₂ * τ ^ (-p - 1))
  have hp₀ : 0 < p := by dsimp [p]; linarith [D.hΔ]
  have hp₃ : p < 3 := by dsimp [p]; linarith [D.hΔ']
  have hm : Integrable m := by
    have hsmall : IntegrableOn (fun τ : ℝ => τ ^ (2 - p)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hlarge : IntegrableOn (fun τ : ℝ => τ ^ (-p - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    exact ((integrable_indicator_iff measurableSet_Ioc).2 (hsmall.const_mul b₁)).add
      ((integrable_indicator_iff measurableSet_Ioi).2 (hlarge.const_mul b₂))
  have hFI : Integrable (fun q : ℝ × E3 => F q.1 q.2) (μ.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hmeas : Measurable (fun y : E3 => u (τ⁻¹ • (x - y))) := by fun_prop
      have hw' : Integrable w := Cov141.cs_int hw hws
      have h := hw'.mul_bdd (c := U) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hU (τ⁻¹ • (x - y)))
      exact h.const_mul (τ ^ (-p - 1))
    · refine hm.integrableOn.mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _), F, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hτ.le _), integral_const_mul]
      by_cases hsmall : τ ≤ 1
      · have hmass : (∫ y : E3, |u (τ⁻¹ • (x - y))|) = τ ^ 3 * ∫ y : E3, |u y| := by
          rw [integral_sub_left_eq_self (fun y : E3 => |u (τ⁻¹ • y)|) volume x]
          rw [Measure.integral_comp_smul (volume : Measure E3) (fun y => |u y|) (τ⁻¹), abs_of_pos (inv_pos.2 (pow_pos (inv_pos.2 hτ) _)), inv_pow, inv_inv,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
        have hInt : Integrable (fun y : E3 => W * |u (τ⁻¹ • (x - y))|) :=
          ((huI.comp_smul (inv_ne_zero hτ.ne')).comp_sub_left x).const_mul _
        have hmul : Integrable (fun y : E3 => |w y| * |u (τ⁻¹ • (x - y))|) :=
          huI.comp_smul (inv_ne_zero hτ.ne') |>.comp_sub_left x |>.bdd_mul
            (c := W) hw.abs.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by simp [hW y])
        have hle : (∫ y : E3, |w y| * |u (τ⁻¹ • (x - y))|) ≤ ∫ y : E3, W * |u (τ⁻¹ • (x - y))| :=
          integral_mono hmul hInt fun y => mul_le_mul_of_nonneg_right (hW y) (abs_nonneg _)
        refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hτ.le _)).trans_eq ?_
        rw [integral_const_mul, hmass]
        simp only [m, Pi.add_apply, indicator_of_mem (show τ ∈ Ioc (0 : ℝ) 1 from ⟨hτ, hsmall⟩),
          indicator_of_notMem (show τ ∉ Ioi (1 : ℝ) from not_lt.mpr hsmall), add_zero, b₁]
        rw [← Real.rpow_natCast τ 3]
        norm_num only [Nat.cast_ofNat]
        rw [show τ ^ (-p - 1) * (W * (τ ^ (3 : ℝ) * ∫ y, |u y|)) =
          (W * ∫ y, |u y|) * (τ ^ (-p - 1) * τ ^ (3 : ℝ)) by ring,
          ← Real.rpow_add hτ, show -p - 1 + 3 = 2 - p by ring]
      · have hmul : Integrable (fun y : E3 => |w y| * |u (τ⁻¹ • (x - y))|) :=
          hwI.mul_bdd (c := U) (hu.abs.comp ((continuous_const_smul _).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => by simp [hU _])
        have hle := integral_mono hmul (hwI.mul_const U) (fun y => mul_le_mul_of_nonneg_left (hU _) (abs_nonneg _))
        refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hτ.le _)).trans_eq ?_
        simp only [m, Pi.add_apply, indicator_of_notMem (show τ ∉ Ioc (0 : ℝ) 1 from fun h => hsmall h.2),
          indicator_of_mem (show τ ∈ Ioi (1 : ℝ) from lt_of_not_ge hsmall), zero_add, b₂, integral_mul_const]
        ring
  rw [full_noiseCovariance_integral]
  have hpre : (∫ τ in Ioi (0 : ℝ), ∫ y : E3,
      (D.S τ : E3 → ℝ) (x - y) * (D.S τ : E3 → ℝ) (-y)) = ∫ τ in Ioi (0 : ℝ), ∫ y, F τ y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have he := shellCovariance_slice D hτ x 0
    simp only [zero_sub, sub_zero] at he
    rw [he, ← Cov141.cv_sm (sm_cont _) (sm_cont _) hgs hρs,
      Cov141.sm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← smul_sub]
  rw [hpre, integral_integral_swap hFI]
  unfold Cov141.sm fullUnsmoothedCovariance
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [one_smul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ => by unfold F; dsimp [p, u, w]; ring)

end ConformalPhi4.Flow.FC
