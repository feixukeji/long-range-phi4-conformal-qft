import ConformalPhi4.Cov141
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A11、C6 中参照协方差的壳积分。 -/

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4.Cov141

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- 参照协方差在整个尺度区间上的四次流系数。 -/
noncomputable def referenceA (μ : Measure E) (p : ℝ) (u : E → ℝ) (L : ℝ) : ℝ :=
  36 * ∫ x, ((L ^ p * PU p u 0 1 (L • x)) ^ 2 - (PU p u 0 1 x) ^ 2) ∂μ

private lemma PU_upper_scale {p : ℝ} {u : E → ℝ} {t : ℝ} (ht : 0 < t) (x : E) :
    PU p u 0 t x = t ^ p * PU p u 0 1 (t • x) := by
  have h := PU_scale (p := p) (u := u) ht le_rfl ht.le (t • x)
  rw [zero_div, div_self ht.ne', inv_smul_smul₀ ht.ne'] at h
  rw [← h, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma PU_sq_sub {p : ℝ} {u : E → ℝ} (hp : 1 ≤ p) (hu : Continuous u)
    (L : ℝ) (x : E) :
    (PU p u 0 L x) ^ 2 - (PU p u 0 1 x) ^ 2 =
      ∫ t in 1..L, 2 * (t ^ (p - 1) * u (t • x)) * PU p u 0 t x := by
  have hc := cont_int hp hu x
  have hderiv (t : ℝ) : HasDerivAt (fun s => PU p u 0 s x)
      (t ^ (p - 1) * u (t • x)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd (t : ℝ) : HasDerivAt (fun s => (PU p u 0 s x) ^ 2)
      (2 * (t ^ (p - 1) * u (t • x)) * PU p u 0 t x) t := by
    have hval : 2 * (t ^ (p - 1) * u (t • x)) * PU p u 0 t x =
        (2 : ℕ) * PU p u 0 t x ^ ((2 : ℕ) - 1) * (t ^ (p - 1) * u (t • x)) := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, mul_comm]
    rw [hval]
    exact (hderiv t).pow 2
  have hc' : Continuous fun t => PU p u 0 t x :=
    continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hci : Continuous fun t => 2 * (t ^ (p - 1) * u (t • x)) * PU p u 0 t x :=
    (continuous_const.mul hc).mul hc'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hci.intervalIntegrable 1 L)).symm

/-- A11 的壳积分公式，空间维数取三。 -/
theorem referenceA_eq (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} {u : E → ℝ} {K L : ℝ}
    (hE : Module.finrank ℝ E = 3)
    (hp : 1 ≤ p) (hu : UOk u K) (hL : 1 ≤ L) :
    referenceA μ p u L =
      72 * (∫ x, u x * PU p u 0 1 x ∂μ) * ∫ t in 1..L, t ^ (2 * p - 4) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let f (t : ℝ) (x : E) := t ^ (2 * p - 1) * (u (t • x) * PU p u 0 1 (t • x))
  have hf : Continuous f.uncurry := by
    have hc := PU_cont hp hu.cont 0 1
    have hpow := Real.continuous_rpow_const (by linarith : 0 ≤ 2 * p - 1)
    exact (hpow.comp continuous_fst).mul
      ((hu.cont.comp (continuous_fst.smul continuous_snd)).mul
        (hc.comp (continuous_fst.smul continuous_snd)))
  have hfi : Integrable f.uncurry ((volume.restrict (uIoc 1 L)).prod μ) := by
    let A : Set E := Metric.closedBall 0 (1 / 2)
    have hA : IsCompact A := isCompact_closedBall _ _
    have hi : IntegrableOn f.uncurry (Icc 1 L ×ˢ A) (volume.prod μ) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hA)
    rw [uIoc_of_le hL, Measure.restrict_prod_eq_prod_univ]
    have hsub : Ioc 1 L ×ˢ A ⊆ Icc 1 L ×ˢ A :=
      fun q hq => ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩
    have hi' : IntegrableOn f.uncurry (Ioc 1 L ×ˢ A)
        ((volume.prod μ).restrict (Ioc 1 L ×ˢ univ)) :=
      (hi.mono_set hsub).mono_measure Measure.restrict_le_self
    refine hi'.integrable_of_ae_notMem_eq_zero ?_
    filter_upwards [ae_restrict_mem (μ := volume.prod μ) (measurableSet_Ioc.prod MeasurableSet.univ)]
      with q hq hn
    have ht : q.1 ∈ Ioc 1 L := hq.1
    have hx : q.2 ∉ A := fun hx => hn ⟨ht, hx⟩
    have hx' : 1 / 2 < ‖q.2‖ := by simpa [A] using hx
    dsimp [f, Function.uncurry]
    rw [hu.supp (q.1 • q.2) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht.1)]
      exact hx'.le.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1.le)), zero_mul, mul_zero]
  have hpoint (x : E) : (L ^ p * PU p u 0 1 (L • x)) ^ 2 - (PU p u 0 1 x) ^ 2 =
      2 * ∫ t in 1..L, f t x := by
    rw [← PU_upper_scale hL0, PU_sq_sub hp hu.cont, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hL] at ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    rw [PU_upper_scale ht0]
    dsimp [f]
    rw [show 2 * (t ^ (p - 1) * u (t • x)) * (t ^ p * PU p u 0 1 (t • x)) =
      2 * (t ^ (p - 1) * t ^ p) * (u (t • x) * PU p u 0 1 (t • x)) by ring,
      ← Real.rpow_add ht0, show p - 1 + p = 2 * p - 1 by ring]
    ring
  unfold referenceA
  simp_rw [hpoint]
  rw [integral_const_mul, ← intervalIntegral_integral_swap hfi]
  have hscale (t : ℝ) (ht : t ∈ uIcc 1 L) :
      (∫ x, f t x ∂μ) = t ^ (2 * p - 4) * (∫ x, u x * PU p u 0 1 x ∂μ) := by
    rw [uIcc_of_le hL] at ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    dsimp [f]
    rw [integral_const_mul,
      Measure.integral_comp_smul μ (fun x => u x * PU p u 0 1 x) t,
      hE, abs_of_pos (inv_pos.mpr (pow_pos ht0 _)), smul_eq_mul, ← mul_assoc,
      ← Real.rpow_natCast, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    congr 1
    ring
  rw [intervalIntegral.integral_congr hscale, intervalIntegral.integral_mul_const]
  ring

private lemma PU_one_antitone {p q : ℝ} {u : E → ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (x : E) :
    PU q u 0 1 x ≤ PU p u 0 1 x := by
  unfold PU
  refine intervalIntegral.integral_mono_on zero_le_one
    ((cont_int (hp.trans hpq) hu x).intervalIntegrable _ _)
    ((cont_int hp hu x).intervalIntegrable _ _) fun t ht => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 (by linarith) (by linarith)) (hn _)

private lemma overlap_integrable (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} {K p : ℝ} (hu : UOk u K) (hp : 1 ≤ p) :
    Integrable (fun x => u x * PU p u 0 1 x) μ := by
  have hs : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (1 / 2)) fun x hx =>
      hu.supp x (by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le)
  exact (hu.cont.mul (PU_cont hp hu.cont 0 1)).integrable_of_hasCompactSupport hs.mul_right

/-- 参照壳积分中空间积分的正下界和上界可先于 ε 取得。 -/
theorem referenceOverlap_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} {K : ℝ} (hu : UOk u K) (hn : ∀ x, 0 ≤ u x) (h0 : 0 < u 0) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ p ∈ Icc (1 : ℝ) 2,
      lo ≤ (∫ x, u x * PU p u 0 1 x ∂μ) ∧
      (∫ x, u x * PU p u 0 1 x ∂μ) ≤ hi := by
  refine ⟨∫ x, u x * PU 2 u 0 1 x ∂μ, ∫ x, u x * PU 1 u 0 1 x ∂μ, ?_, ?_⟩
  · have hc : Continuous (fun x => u x * PU 2 u 0 1 x) :=
      hu.cont.mul (PU_cont (by norm_num) hu.cont 0 1)
    have hp0 : PU 2 u 0 1 0 = (u 0) / 2 := by
      simp only [PU, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_zero]
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    refine integral_pos_of_integrable_nonneg_nonzero hc
      (overlap_integrable μ hu (by norm_num)) ?_ (x := (0 : E)) ?_
    · intro x
      exact mul_nonneg (hn x) (intervalIntegral.integral_nonneg zero_le_one
        fun t ht => mul_nonneg (Real.rpow_nonneg ht.1 _) (hn _))
    · rw [hp0]
      exact (mul_pos h0 (by positivity)).ne'
  · intro p hp
    have hp1 : 1 ≤ p := hp.1
    refine ⟨integral_mono (overlap_integrable μ hu (by norm_num))
      (overlap_integrable μ hu hp1) ?_, integral_mono (overlap_integrable μ hu hp1)
      (overlap_integrable μ hu le_rfl) ?_⟩
    · exact fun x => mul_le_mul_of_nonneg_left (PU_one_antitone hp1 hp.2 hu.cont hn x) (hn x)
    · exact fun x => mul_le_mul_of_nonneg_left (PU_one_antitone le_rfl hp1 hu.cont hn x) (hn x)

private lemma timeShell_bounds {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hsmall : ε * Real.log L ≤ 1) :
    Real.exp (-1) * Real.log L ≤ (∫ t in 1..L, t ^ (-1 - ε)) ∧
      (∫ t in 1..L, t ^ (-1 - ε)) ≤ Real.log L := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hzero : (0 : ℝ) ∉ uIcc 1 L := by
    rw [uIcc_of_le hL]
    simp
  have hi (r : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ r) volume 1 L :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 L := by
    simpa only [Real.rpow_neg_one] using hi (-1)
  have heq : (∫ t in 1..L, t⁻¹) = Real.log L := by
    rw [integral_inv_of_pos zero_lt_one hL0, div_one]
  rw [← heq, ← intervalIntegral.integral_const_mul]
  have hpoint : ∀ t ∈ Icc 1 L,
      Real.exp (-1) * t⁻¹ ≤ t ^ (-1 - ε) ∧ t ^ (-1 - ε) ≤ t⁻¹ := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hlog : ε * Real.log t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 ht.2) hε).trans hsmall
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]
    exact ⟨by
      rw [mul_comm (Real.exp (-1)), Real.rpow_def_of_pos ht0]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (inv_nonneg.mpr ht0.le),
      mul_le_of_le_one_right (inv_nonneg.mpr ht0.le)
        (Real.rpow_le_one_of_one_le_of_nonpos ht.1 (neg_nonpos.mpr hε))⟩
  exact ⟨intervalIntegral.integral_mono_on hL (hinv.const_mul _) (hi _) (fun t ht => (hpoint t ht).1),
    intervalIntegral.integral_mono_on hL (hi _) hinv (fun t ht => (hpoint t ht).2)⟩

/-- C6：对固定的非负参照壳核，四次流系数与 log L 一致可比。 -/
theorem referenceA_log_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} {K : ℝ} (hE : Module.finrank ℝ E = 3) (hu : UOk u K)
    (hn : ∀ x, 0 ≤ u x) (h0 : 0 < u 0) :
    ∃ B > 0, ∀ (L ε : ℝ), 1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
      Real.log L / B ≤ referenceA μ ((3 - ε) / 2) u L ∧
      referenceA μ ((3 - ε) / 2) u L ≤ B * Real.log L := by
  obtain ⟨lo, hi, hlo, hb⟩ := referenceOverlap_bounds μ hu hn h0
  let B := max (72 * hi) (72 * lo * Real.exp (-1))⁻¹
  have hpos : 0 < 72 * lo * Real.exp (-1) := by positivity
  have hB : 0 < B := (inv_pos.mpr hpos).trans_le (le_max_right _ _)
  refine ⟨B, hB, fun L ε hL hε hε1 hs => ?_⟩
  have hp : (3 - ε) / 2 ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  obtain ⟨hmin, hmax⟩ := hb _ hp
  obtain ⟨hshmin, hshmax⟩ := timeShell_bounds hL hε hs
  have hlog := Real.log_nonneg hL
  have hsh0 := (mul_nonneg (Real.exp_pos _).le hlog).trans hshmin
  rw [referenceA_eq μ hE hp.1 hu hL, show 2 * ((3 - ε) / 2) - 4 = -1 - ε by ring]
  refine ⟨?_, ?_⟩
  · have hr : B⁻¹ ≤ 72 * lo * Real.exp (-1) := by
      rw [← inv_inv (72 * lo * Real.exp (-1))]
      exact inv_anti₀ (inv_pos.mpr hpos) (le_max_right _ _)
    calc
      Real.log L / B = B⁻¹ * Real.log L := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (72 * lo * Real.exp (-1)) * Real.log L := mul_le_mul_of_nonneg_right hr hlog
      _ = (72 * lo) * (Real.exp (-1) * Real.log L) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmin (by norm_num)) hshmin
        (mul_nonneg (Real.exp_pos _).le hlog) (mul_nonneg (by norm_num) (hlo.le.trans hmin))
  · calc
      _ ≤ (72 * hi) * Real.log L := mul_le_mul
        (mul_le_mul_of_nonneg_left hmax (by norm_num)) hshmax hsh0
        (mul_nonneg (by norm_num) (hlo.le.trans (hmin.trans hmax)))
      _ ≤ B * Real.log L := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog

end ConformalPhi4.Cov141
