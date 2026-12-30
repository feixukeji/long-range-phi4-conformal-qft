import ConformalPhi4.PremiseCovarianceBounds

/-! The L¹ bound in C3 for the concrete fluctuation shell. -/

open MeasureTheory Set
open scoped Convolution

namespace ConformalPhi4.Flow.FC

theorem shell_abs_integrable (D : CD) (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y : E3 => |(pw l (D.S τ) : E3 → ℝ) y|) :=
  Cov141.cs_int (sm_cont (pw l (D.S τ))).abs (fun _ hy => by
    rw [show (pw l (D.S τ) : E3 → ℝ) _ = 0 from D.S_supp hτ hy l, abs_zero])

theorem shell_abs_mass (D : CD) (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) :
    (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|) ≤ D.cS l * (if τ ≤ 1 then τ ^ (1 - D.Δ) else τ ^ (1 - D.Δ - l.length)) := by
  let R := if τ ≤ 1 then 1 / 2 else τ / 2
  let M := if τ ≤ 1 then D.cS l * τ ^ (1 - D.Δ) else D.cS l * τ ^ (-(D.Δ + 2 + l.length))
  have hR : τ / 4 + 1 / 16 ≤ R := by unfold R; split_ifs <;> linarith
  have hR0 : 0 ≤ R := (by positivity : 0 ≤ τ / 4 + 1 / 16).trans hR
  let B := Metric.closedBall (0 : E3) R
  have hvol : (volume : Measure E3) B = ENNReal.ofReal ((2 * R) ^ 3) := by
    rw [show B = Metric.closedBall (0 : E3) R from rfl, Real.volume_pi_closedBall _ hR0]
    norm_num
  have hb : (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|) = ∫ y in B, |(pw l (D.S τ) : E3 → ℝ) y| := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hny : R < ‖y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
    have h := D.S_supp hτ (hR.trans_lt hny) l
    simpa only [abs_zero] using congrArg abs h
  have ha : |(∫ y in B, |(pw l (D.S τ) : E3 → ℝ) y|)| ≤ M * (2 * R) ^ 3 := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B)
      (f := fun y : E3 => |(pw l (D.S τ) : E3 → ℝ) y|) (by rw [hvol]; exact ENNReal.ofReal_lt_top)
      (C := M) (fun y _ => ?_)
    · have hpow : 0 ≤ (2 * R) ^ 3 := pow_nonneg (mul_nonneg (by norm_num) hR0) _
      simpa only [Real.norm_eq_abs, Measure.real, hvol, ENNReal.toReal_ofReal hpow] using h
    · rw [Real.norm_eq_abs, abs_abs]
      unfold M
      split_ifs
      · exact D.S_small l hτ y
      · exact D.S_big l hτ y
  rw [hb, ← abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine ha.trans (le_of_eq ?_)
  unfold M R
  split_ifs
  · norm_num
  · rw [show 2 * (τ / 2) = τ by ring, mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hτ]
    congr 2
    push_cast
    ring

private theorem shell_abs_pair_mass (D : CD) (l : List (Fin 3)) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) :
    (∫ x : E3, ∫ y : E3, |D.kS [] 0 (τ, y)| * |D.kS l (r • x) (τ, y)|) =
      (r ^ 3)⁻¹ * ((∫ y : E3, |(D.S τ : E3 → ℝ) y|) * (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|)) := by
  let f (y : E3) := |(pw l (D.S τ) : E3 → ℝ) y|
  let g (y : E3) := |(D.S τ : E3 → ℝ) (-y)|
  let k (x : E3) := ∫ y : E3, g y * f (x - y)
  have hk (x : E3) : (∫ y : E3, |D.kS [] 0 (τ, y)| * |D.kS l (r • x) (τ, y)|) = k (r • x) := by
    simp only [CD.kS, if_pos hτ, pw_nil, zero_sub, k, f, g]
  simp_rw [hk]
  rw [Measure.integral_comp_smul, abs_of_pos (inv_pos.2 (pow_pos hr _)),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hf := shell_abs_integrable D l hτ
  have hf₀ := shell_abs_integrable D [] hτ
  have hg : Integrable g := (Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg |>.2 hf₀
  change _ • (∫ x, (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x) = _
  rw [integral_convolution _ hg hf, show (∫ y, g y) = ∫ y : E3, |(D.S τ : E3 → ℝ) y| from
    integral_neg_eq_self (fun y => |(D.S τ : E3 → ℝ) y|) volume]
  rfl


/-- A time-profile bound for the product of the spatial masses controls the differentiated
shell after rescaling. -/
theorem noiseGamma_pw_abs_integral_le (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (l : List (Fin 3)) (m : ℝ → ℝ) (hm : IntegrableOn m (CD.Tl L i))
    (hbound : ∀ τ ∈ CD.Tl L i, (∫ y : E3, |(D.S τ : E3 → ℝ) y|) *
      (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|) ≤ m τ) :
    let r := (L : ℝ) ^ i
    (∫ z : E3, |(pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) z|) ≤
      (r ^ (2 * D.Δ) * r ^ l.length * (r ^ 3)⁻¹) * ∫ τ in CD.Tl L i, m τ := by
  let r := (L : ℝ) ^ i
  let p := 2 * D.Δ
  have hr : 0 < r := pow_pos (by exact_mod_cast hL.pos) _
  let F (τ : ℝ) (x : E3) := ∫ y : E3, |D.kS [] 0 (τ, y)| * |D.kS l (r • x) (τ, y)|
  have hF0 (τ : ℝ) (x : E3) : 0 ≤ F τ x := integral_nonneg fun _ => by positivity
  have hF : Measurable (fun q : ℝ × E3 => F q.1 q.2) := by
    have hf := D.kS_joint l
    have hMeas := ((D.kS_joint []).comp (by fun_prop : Measurable (fun q : (ℝ × E3) × E3 => ((0 : E3), (q.1.1, q.2))))).abs.mul
      (hf.comp (by fun_prop : Measurable (fun q : (ℝ × E3) × E3 => (r • q.1.2, (q.1.1, q.2))))).abs
    exact hMeas.stronglyMeasurable.integral_prod_right'.measurable
  let ν := (volume : Measure ℝ).restrict (CD.Tl L i)
  have hnorm (τ : ℝ) (hτ : τ ∈ CD.Tl L i) : (∫ x, F τ x) ≤ (r ^ 3)⁻¹ * m τ := by
    rw [shell_abs_pair_mass D l (CD.Tl_pos hL.pos hτ) hr]
    exact mul_le_mul_of_nonneg_left (hbound τ hτ) (by positivity)
  have hFI : Integrable (fun q : ℝ × E3 => F q.1 q.2) (ν.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (CD.Tl_meas i)] with τ hτ
      let f (y : E3) := |(pw l (D.S τ) : E3 → ℝ) y|
      let g (y : E3) := |(D.S τ : E3 → ℝ) (-y)|
      have hf := shell_abs_integrable D l (CD.Tl_pos hL.pos hτ)
      have hg : Integrable g := (Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg |>.2
        (shell_abs_integrable D [] (CD.Tl_pos hL.pos hτ))
      change Integrable (fun x => F τ x)
      refine ((hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf).comp_smul hr.ne').congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply, F, CD.kS,
        if_pos (CD.Tl_pos hL.pos hτ), zero_sub, pw_nil, f, g]
      rfl
    · refine (hm.const_mul ((r ^ 3)⁻¹ : ℝ)).mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (CD.Tl_meas i)] with τ hτ
      have hnorm_integral : (∫ x, ‖F τ x‖) = ∫ x, F τ x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (hF0 τ x))
      rw [hnorm_integral, Real.norm_of_nonneg (integral_nonneg (hF0 τ))]
      exact hnorm τ hτ
  have hΓ : HasCompactSupport (noiseGamma D L i) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) L) fun z hz => ?_
    have he : ‖z‖ ≤ BMS.euclideanLength z := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      (fun j => PiLp.norm_apply_le (WithLp.toLp 2 z : R3) j)
    have hz' : (L : ℝ) < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact noiseGamma_euclidean_support D (by omega : 3 ≤ L) (i := i) (hz'.le.trans he)
  have hΓI : Integrable (fun z => |(pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) z|) :=
    ((sm_cont _).abs).integrable_of_hasCompactSupport (pw_cpt hΓ l).abs
  have hpt (x : E3) : |(pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) x| ≤
      (r ^ p * r ^ l.length) * ∫ τ in CD.Tl L i, F τ x := by
    rw [pw_noiseGammaSmooth, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ p * r ^ l.length)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hI : IntegrableOn (fun q => |D.kS [] 0 q| * |D.kS l (r • x) q|)
        (CD.Tl L i ×ˢ (univ : Set E3)) :=
      ((D.kS_mem [] 0).norm.integrable_mul (D.kS_mem l (r • x)).norm).integrableOn
    have heq : (∫ τ in CD.Tl L i, ∫ y : E3, (D.S τ : E3 → ℝ) (-y) *
        (pw l (D.S τ) : E3 → ℝ) (r • x - y)) = ∫ q in CD.Tl L i ×ˢ (univ : Set E3),
          D.kS [] 0 q * D.kS l (r • x) q := by
      have hJ : IntegrableOn (fun q => D.kS [] 0 q * D.kS l (r • x) q)
          (CD.Tl L i ×ˢ (univ : Set E3)) :=
        ((D.kS_mem [] 0).integrable_mul (D.kS_mem l (r • x))).integrableOn
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hJ
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hJ]
      refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
      simp [CD.kS, CD.Tl_pos hL.pos hτ]
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hI
    simp only [Real.norm_eq_abs, abs_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hI]
  calc
    _ ≤ ∫ x, (r ^ p * r ^ l.length) * ∫ τ in CD.Tl L i, F τ x :=
      integral_mono hΓI (hFI.integral_prod_right.const_mul _) hpt
    _ = (r ^ p * r ^ l.length) * ∫ τ in CD.Tl L i, ∫ x, F τ x := by
      rw [integral_const_mul, ← integral_integral_swap hFI]
    _ ≤ (r ^ p * r ^ l.length) * ∫ τ in CD.Tl L i, (r ^ 3)⁻¹ * m τ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono_ae hFI.integral_prod_left (hm.const_mul _) ((ae_restrict_mem (CD.Tl_meas i)).mono hnorm)
    _ = _ := by rw [integral_const_mul, ← mul_assoc]

/-- The L¹ mass of a normalized shell has the C3 power of L. -/
theorem noiseGamma_abs_mass (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L) (hΔ : D.Δ ≤ 3 / 4) (i : ℕ) :
    (∫ z : E3, |noiseGamma D L i z|) ≤ D.cS [] ^ 2 * (L : ℝ) ^ (3 - 2 * D.Δ) := by
  let r := (L : ℝ) ^ i
  let p := 2 * D.Δ
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hr : 0 < r := pow_pos hLr _
  have hrL : 0 < r * L := mul_pos hr hLr
  have h₂ : 1 ≤ 3 - p := by dsimp [p]; linarith
  let F (τ : ℝ) (x : E3) := ∫ y : E3, |D.kS [] 0 (τ, y)| * |D.kS [] (r • x) (τ, y)|
  have hF0 (τ : ℝ) (x : E3) : 0 ≤ F τ x := integral_nonneg fun _ => by positivity
  have hF : Measurable (fun q : ℝ × E3 => F q.1 q.2) := by
    have hf := D.kS_joint []
    have hMeas := (hf.comp (by fun_prop : Measurable (fun q : (ℝ × E3) × E3 => ((0 : E3), (q.1.1, q.2))))).abs.mul
      (hf.comp (by fun_prop : Measurable (fun q : (ℝ × E3) × E3 => (r • q.1.2, (q.1.1, q.2))))).abs
    exact hMeas.stronglyMeasurable.integral_prod_right'.measurable
  let ν := (volume : Measure ℝ).restrict (CD.Tl L i)
  have hnorm (τ : ℝ) (hτ : τ ∈ CD.Tl L i) : (∫ x, F τ x) ≤
      (r ^ 3)⁻¹ * (D.cS [] ^ 2 * τ ^ (2 - p)) := by
    have hτp := CD.Tl_pos hL.pos hτ
    rw [shell_abs_pair_mass D [] hτp hr, pw_nil, ← pow_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) (by simpa [pw_nil] using shell_abs_mass D [] hτp) 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hτp.le]
    congr 2
    dsimp [p]
    push_cast
    ring
  have hb : IntegrableOn (fun τ : ℝ => (r ^ 3)⁻¹ * (D.cS [] ^ 2 * τ ^ (2 - p))) (Ioc 0 (r * L)) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r * L) (r := 2 - p) (by linarith)
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hrL.le).1 h).const_mul _).const_mul _
  have hsub : CD.Tl L i ⊆ Ioc 0 (r * L) := fun τ hτ =>
    ⟨CD.Tl_pos hL.pos hτ, by simpa only [pow_succ] using CD.Tl_le hL.pos hτ⟩
  have hFI : Integrable (fun q : ℝ × E3 => F q.1 q.2) (ν.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (CD.Tl_meas i)] with τ hτ
      let f (y : E3) := |(D.S τ : E3 → ℝ) y|
      let g (y : E3) := f (-y)
      have hf := shell_abs_integrable D [] (CD.Tl_pos hL.pos hτ)
      have hg : Integrable g := (Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg |>.2 hf
      change Integrable (fun x => F τ x)
      refine ((hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf).comp_smul hr.ne').congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply, F, CD.kS,
        if_pos (CD.Tl_pos hL.pos hτ), zero_sub, pw_nil, f, g]
      rfl
    · refine (hb.mono_set hsub).mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (CD.Tl_meas i)] with τ hτ
      have hnorm_integral : (∫ x, ‖F τ x‖) = ∫ x, F τ x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (hF0 τ x))
      rw [hnorm_integral, Real.norm_of_nonneg (integral_nonneg (hF0 τ))]
      exact hnorm τ hτ
  have hΓI : Integrable (fun z => |noiseGamma D L i z|) := by
    apply ((noiseGamma_contDiff D P hL h180 i).continuous.abs).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) L) fun z hz => ?_
    have he : ‖z‖ ≤ BMS.euclideanLength z := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      (fun j => PiLp.norm_apply_le (WithLp.toLp 2 z : R3) j)
    have hz' : (L : ℝ) < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [noiseGamma_euclidean_support D (by omega : 3 ≤ L) (i := i) (hz'.le.trans he), abs_zero]
  have hpt (x : E3) : |noiseGamma D L i x| ≤ r ^ p * ∫ τ in CD.Tl L i, F τ x := by
    rw [noiseGamma_integral_pair D hL.pos, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hI : IntegrableOn (fun q => |D.kS [] 0 q| * |D.kS [] (r • x) q|)
        (CD.Tl L i ×ˢ (univ : Set E3)) :=
      ((D.kS_mem [] 0).norm.integrable_mul (D.kS_mem [] (r • x)).norm).integrableOn
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hI
    change (∫ q in CD.Tl L i ×ˢ (univ : Set E3), ‖D.kS [] (r • x) q * D.kS [] 0 q‖) = _
    simp_rw [Real.norm_eq_abs, abs_mul, mul_comm (|D.kS [] (r • x) _|) (|D.kS [] 0 _|)]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hI]
  calc
    _ ≤ ∫ x, r ^ p * ∫ τ in CD.Tl L i, F τ x := integral_mono hΓI (hFI.integral_prod_right.const_mul _) hpt
    _ = r ^ p * ∫ τ in CD.Tl L i, ∫ x, F τ x := by
      rw [integral_const_mul, ← integral_integral_swap hFI]
    _ ≤ r ^ p * ∫ τ in Ioc 0 (r * L), (r ^ 3)⁻¹ * (D.cS [] ^ 2 * τ ^ (2 - p)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (integral_mono_ae hFI.integral_prod_left (hb.mono_set hsub) ?_).trans ?_
      · exact (ae_restrict_mem (CD.Tl_meas i)).mono hnorm
      · exact setIntegral_mono_set hb ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => by
          have := hτ.1
          positivity) (Filter.Eventually.of_forall fun τ hτ => hsub hτ)
    _ = D.cS [] ^ 2 * (L : ℝ) ^ (3 - p) / (3 - p) := by
      rw [integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hrL.le,
        integral_rpow (Or.inl (by linarith)), show 2 - p + 1 = 3 - p by ring,
        Real.zero_rpow (by linarith), sub_zero, Real.mul_rpow hr.le hLr.le,
        ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
      norm_num only [Nat.cast_ofNat]
      rw [show r ^ p * (r ^ (-3 : ℝ) * (D.cS [] ^ 2 * (r ^ (3 - p) * (L : ℝ) ^ (3 - p) / (3 - p)))) =
          (r ^ p * r ^ (-3 : ℝ) * r ^ (3 - p)) * (D.cS [] ^ 2 * (L : ℝ) ^ (3 - p) / (3 - p)) by ring,
        ← Real.rpow_add hr, ← Real.rpow_add hr, show p + -3 + (3 - p) = 0 by ring,
        Real.rpow_zero, one_mul]
    _ ≤ _ := div_le_self (by positivity) h₂


private theorem shell_mass_product (D : CD) (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) :
    (∫ y : E3, |(D.S τ : E3 → ℝ) y|) * (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|) ≤
      D.cS [] * D.cS l * (if τ ≤ 1 then τ ^ (2 - 2 * D.Δ) else τ ^ (2 - 2 * D.Δ - l.length)) := by
  have h₁ := shell_abs_mass D [] hτ
  simp only [pw_nil, List.length_nil, Nat.cast_zero, sub_zero, ite_self] at h₁
  refine (mul_le_mul h₁ (shell_abs_mass D l hτ) (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (D.cS_nonneg _) (Real.rpow_nonneg hτ.le _))).trans_eq ?_
  split_ifs <;> rw [mul_mul_mul_comm, ← Real.rpow_add hτ] <;> congr 2 <;> ring

/-- Uniform L¹ estimates for derivatives of order at least two. -/
theorem noiseGamma_pw_L1 (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) (i : ℕ) (l : List (Fin 3))
    (hl : 2 ≤ l.length) :
    (∫ z : E3, |(pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) z|) ≤ 4 * (D.cS [] * D.cS l) := by
  let r := (L : ℝ) ^ i
  let p := 2 * D.Δ
  let n : ℝ := l.length
  let b := D.cS [] * D.cS l
  have hb : 0 ≤ b := mul_nonneg (D.cS_nonneg _) (D.cS_nonneg _)
  have hp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hr : 0 < r := pow_pos hp _
  have hn : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hl
  have hk₁ : 1 ≤ 3 - p := by dsimp [p]; linarith
  have hk₂ : 2 / 5 ≤ p + n - 3 := by dsimp [p]; linarith
  have hk₁p : 0 < 3 - p := lt_of_lt_of_le zero_lt_one hk₁
  have hk₂p : 0 < p + n - 3 := lt_of_lt_of_le (by norm_num) hk₂
  have htail (a : ℝ) (ha : 0 < a) :
      (∫ τ in Ioi a, b * τ ^ (2 - p - n)) = b * (a ^ (3 - p - n) / (p + n - 3)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha]
    rw [show 2 - p - n + 1 = 3 - p - n by ring, show 3 - p - n = -(p + n - 3) by ring, neg_div_neg_eq]
  have htailI (a : ℝ) (ha : 0 < a) : IntegrableOn (fun τ : ℝ => b * τ ^ (2 - p - n)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul b
  by_cases hi : i = 0
  · let u := (Ioc (0 : ℝ) 1).indicator (fun τ : ℝ => b * τ ^ (2 - p))
    let v := (Ioi (1 : ℝ)).indicator (fun τ : ℝ => b * τ ^ (2 - p - n))
    let m := u + v
    have hsmall : IntegrableOn (fun τ : ℝ => b * τ ^ (2 - p)) (Ioc 0 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 2 - p) (by linarith)
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h)).const_mul _
    have hu : Integrable u := (integrable_indicator_iff measurableSet_Ioc).2 hsmall
    have hv : Integrable v := (integrable_indicator_iff measurableSet_Ioi).2 (htailI 1 one_pos)
    have hm : Integrable m := hu.add hv
    have hm0 (τ : ℝ) : 0 ≤ m τ := by
      change 0 ≤ u τ + v τ
      unfold u v
      exact add_nonneg
        (indicator_nonneg (fun y (hy : y ∈ Ioc (0 : ℝ) 1) => mul_nonneg hb (Real.rpow_nonneg hy.1.le _)) τ)
        (indicator_nonneg (fun y (hy : y ∈ Ioi (1 : ℝ)) =>
          mul_nonneg hb (Real.rpow_nonneg (zero_le_one.trans hy.le) _)) τ)
    have hbound (τ : ℝ) (hτ : τ ∈ CD.Tl L i) :
        (∫ y : E3, |(D.S τ : E3 → ℝ) y|) * (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|) ≤ m τ := by
      have ht := CD.Tl_pos hL.pos hτ
      have h := shell_mass_product D l ht
      change _ ≤ u τ + v τ
      by_cases hle : τ ≤ 1
      · simp only [u, v, indicator_of_mem (show τ ∈ Ioc (0 : ℝ) 1 from ⟨ht, hle⟩),
          indicator_of_notMem (show τ ∉ Ioi (1 : ℝ) from not_lt.mpr hle), add_zero]
        simpa only [if_pos hle, p, b] using h
      · simp only [u, v, indicator_of_notMem (show τ ∉ Ioc (0 : ℝ) 1 from fun h => hle h.2),
          indicator_of_mem (show τ ∈ Ioi (1 : ℝ) from lt_of_not_ge hle), zero_add]
        simpa only [if_neg hle, p, n, b] using h
    have h := noiseGamma_pw_abs_integral_le D P hL h180 i l m hm.integrableOn hbound
    simp only [hi, pow_zero, Real.one_rpow, one_pow, inv_one, mul_one] at h
    rw [← hi] at h
    simp only [one_mul] at h
    refine h.trans ((setIntegral_le_integral hm (Filter.Eventually.of_forall hm0)).trans ?_)
    change (∫ τ, u τ + v τ) ≤ 4 * b
    rw [integral_add hu hv]
    simp only [u, v, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi, htail 1 one_pos,
      Real.one_rpow]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      show 2 - p + 1 = 3 - p by ring, Real.one_rpow, Real.zero_rpow hk₁p.ne', sub_zero]
    have hb₁ : 1 / (3 - p) ≤ 1 := (div_le_one hk₁p).2 hk₁
    have hb₂ : 1 / (p + n - 3) ≤ (5 / 2 : ℝ) := (div_le_iff₀ hk₂p).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hb₁ hb, mul_le_mul_of_nonneg_left hb₂ hb]
  · let m (τ : ℝ) := b * τ ^ (2 - p - n)
    have hr1 : 1 ≤ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    have hsub : CD.Tl L i ⊆ Ioi r := fun τ hτ => by
      simp only [CD.Tl, if_neg hi] at hτ
      exact hτ.1
    have hbound (τ : ℝ) (hτ : τ ∈ CD.Tl L i) :
        (∫ y : E3, |(D.S τ : E3 → ℝ) y|) * (∫ y : E3, |(pw l (D.S τ) : E3 → ℝ) y|) ≤ m τ := by
      have hlarge : ¬ τ ≤ 1 := not_le_of_gt (hr1.trans_lt (hsub hτ))
      simpa only [if_neg hlarge, p, n, b, m] using shell_mass_product D l (CD.Tl_pos hL.pos hτ)
    refine (noiseGamma_pw_abs_integral_le D P hL h180 i l m ((htailI r hr).mono_set hsub) hbound).trans ?_
    change (r ^ p * r ^ l.length * (r ^ 3)⁻¹) * ∫ τ in CD.Tl L i, m τ ≤ 4 * b
    have hle := setIntegral_mono_set (htailI r hr) ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => by
      have hτp : 0 < τ := hr.trans hτ
      change 0 ≤ m τ
      unfold m
      positivity) (Filter.Eventually.of_forall fun τ hτ => hsub hτ)
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
    rw [htail r hr, ← Real.rpow_natCast r l.length]
    change (r ^ p * r ^ n * (r ^ 3)⁻¹) * (b * (r ^ (3 - p - n) / (p + n - 3))) ≤ 4 * b
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (r ^ p * r ^ n * r ^ (-3 : ℝ)) * (b * (r ^ (3 - p - n) / (p + n - 3))) =
        (r ^ p * r ^ n * r ^ (-3 : ℝ) * r ^ (3 - p - n)) * (b / (p + n - 3)) by ring,
      ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, show p + n + -3 + (3 - p - n) = 0 by ring,
      Real.rpow_zero, one_mul]
    rw [div_le_iff₀ hk₂p]
    nlinarith [mul_le_mul_of_nonneg_left hk₂ hb]

end ConformalPhi4.Flow.FC
