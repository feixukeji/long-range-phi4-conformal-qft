/-
带参数的随机函数 `h(ω, y)`，各阶矩对 `y` 一致有界（`UM`）。对加法、乘法封闭；乘以有界、紧支的 `w(y)` 后在乘积空间上可积。
-/
import ConformalPhi4.GaussIBP
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ward1

open Flow.FC

/-- 有界、可测、在一个球外为零。 -/
structure BC (w : E3 → ℝ) : Prop where
  meas : Measurable w
  bd : ∃ M, ∀ y, |w y| ≤ M
  supp : ∃ R : ℝ, ∀ y, R < ‖y‖ → w y = 0

namespace BC

variable {w w' : E3 → ℝ}

lemma mul_bd (h : BC w) (hm : Measurable w') (hb : ∀ R : ℝ, ∃ M, ∀ y, ‖y‖ ≤ R → |w' y| ≤ M) : BC fun y => w y * w' y := by
  obtain ⟨M, hM⟩ := h.bd
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨M', hM'⟩ := hb R
  refine ⟨h.meas.mul hm, ⟨|M| * |M'|, fun y => ?_⟩, ⟨R, fun y hy => by rw [hR y hy, zero_mul]⟩⟩
  by_cases hy : ‖y‖ ≤ R
  · rw [abs_mul]
    exact mul_le_mul ((hM y).trans (le_abs_self _)) ((hM' y hy).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · rw [hR y (not_le.1 hy), zero_mul, abs_zero]; positivity

lemma mul_cont (h : BC w) (hc : Continuous w') : BC fun y => w y * w' y :=
  h.mul_bd hc.measurable fun R => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨M, fun y hy => hM y (by simpa using hy)⟩

lemma mul (h : BC w) (h' : BC w') : BC fun y => w y * w' y :=
  h.mul_bd h'.meas fun _ => by obtain ⟨M, hM⟩ := h'.bd; exact ⟨M, fun y _ => hM y⟩

lemma const_mul (h : BC w) (c : ℝ) : BC fun y => c * w y := by
  have := h.mul_cont (w' := fun _ => c) continuous_const
  simpa [mul_comm] using this

lemma add (h : BC w) (h' : BC w') : BC fun y => w y + w' y := by
  obtain ⟨M, hM⟩ := h.bd
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨M', hM'⟩ := h'.bd
  obtain ⟨R', hR'⟩ := h'.supp
  exact ⟨h.meas.add h'.meas, ⟨M + M', fun y => (abs_add_le _ _).trans (add_le_add (hM y) (hM' y))⟩,
    ⟨max R R', fun y hy => by rw [hR y ((le_max_left _ _).trans_lt hy), hR' y ((le_max_right _ _).trans_lt hy), add_zero]⟩⟩

lemma ofCont (hc : Continuous w) (hs : HasCompactSupport w) : BC w := by
  refine ⟨hc.measurable, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs; exact ⟨M, hM⟩
  · obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E3)
    refine ⟨R, fun y hy => ?_⟩
    by_contra h
    have := hR (subset_tsupport w h)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact absurd hy (not_lt.2 this)

lemma integrable (h : BC w) : Integrable w volume := by
  obtain ⟨M, hM⟩ := h.bd
  obtain ⟨R, hR⟩ := h.supp
  have h1 : IntegrableOn w (Metric.closedBall (0 : E3) R) volume :=
    Measure.integrableOn_of_bounded (M := M) (by
      exact (isCompact_closedBall (0 : E3) R).measure_lt_top.ne) h.meas.aestronglyMeasurable (ae_of_all _ hM)
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h2
  exact hy (hR y (not_le.1 h2))

end BC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- 各阶矩对参数一致有界。 -/
structure UM (P : Measure Ω) (h : Ω → E3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  mom : ∀ p : ℕ, ∃ C : ℝ≥0, ∀ y, ∫⁻ ω, ‖h ω y‖ₑ ^ p ∂P ≤ C

namespace UM

variable {h h' : Ω → E3 → ℝ}

lemma meas_at (hh : UM P h) (y : E3) : Measurable fun ω => h ω y := hh.meas.comp (measurable_id.prodMk measurable_const)

lemma const (c : ℝ) : UM P fun _ _ => c := by
  refine ⟨measurable_const, fun p => ⟨‖c‖₊ ^ p, fun y => ?_⟩⟩
  rw [lintegral_const, measure_univ, mul_one, ENNReal.coe_pow]; rfl

lemma of_le (hh : UM P h) (hm : Measurable (Function.uncurry h')) {c : ℝ} (hle : ∀ ω y, |h' ω y| ≤ c * |h ω y|) : UM P h' := by
  refine ⟨hm, fun p => ?_⟩
  obtain ⟨C, hC⟩ := hh.mom p
  refine ⟨‖c‖₊ ^ p * C, fun y => ?_⟩
  calc ∫⁻ ω, ‖h' ω y‖ₑ ^ p ∂P ≤ ∫⁻ ω, ‖c‖ₑ ^ p * ‖h ω y‖ₑ ^ p ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← mul_pow, ← enorm_mul]
        refine pow_le_pow_left₀ bot_le ?_ p
        refine enorm_le_iff_norm_le.2 ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact (hle ω y).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))
    _ = ‖c‖ₑ ^ p * ∫⁻ ω, ‖h ω y‖ₑ ^ p ∂P := lintegral_const_mul _ ((hh.meas_at y).enorm.pow_const p)
    _ ≤ ‖c‖ₑ ^ p * C := by gcongr; exact hC y
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_pow]; rfl

lemma add (hh : UM P h) (hh' : UM P h') : UM P fun ω y => h ω y + h' ω y := by
  refine ⟨hh.meas.add hh'.meas, fun p => ?_⟩
  obtain ⟨C, hC⟩ := hh.mom p
  obtain ⟨C', hC'⟩ := hh'.mom p
  refine ⟨2 ^ p * (C + C'), fun y => ?_⟩
  calc ∫⁻ ω, ‖h ω y + h' ω y‖ₑ ^ p ∂P ≤ ∫⁻ ω, 2 ^ p * (‖h ω y‖ₑ ^ p + ‖h' ω y‖ₑ ^ p) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (pow_le_pow_left₀ bot_le (enorm_add_le _ _) p).trans ?_
        rcases le_total ‖h ω y‖ₑ ‖h' ω y‖ₑ with h1 | h1
        · calc (‖h ω y‖ₑ + ‖h' ω y‖ₑ) ^ p ≤ (2 * ‖h' ω y‖ₑ) ^ p := by gcongr; rw [two_mul]; gcongr
            _ = 2 ^ p * ‖h' ω y‖ₑ ^ p := mul_pow _ _ _
            _ ≤ _ := by gcongr; exact le_add_self
        · calc (‖h ω y‖ₑ + ‖h' ω y‖ₑ) ^ p ≤ (2 * ‖h ω y‖ₑ) ^ p := by gcongr; rw [two_mul]; gcongr
            _ = 2 ^ p * ‖h ω y‖ₑ ^ p := mul_pow _ _ _
            _ ≤ _ := by gcongr; exact le_self_add
    _ = 2 ^ p * (∫⁻ ω, ‖h ω y‖ₑ ^ p ∂P + ∫⁻ ω, ‖h' ω y‖ₑ ^ p ∂P) := by
        rw [← lintegral_add_left ((hh.meas_at y).enorm.pow_const p)]
        exact lintegral_const_mul _ (((hh.meas_at y).enorm.pow_const p).add ((hh'.meas_at y).enorm.pow_const p))
    _ ≤ 2 ^ p * (C + C') := by gcongr; exacts [hC y, hC' y]
    _ = _ := by push_cast; rfl

lemma mul (hh : UM P h) (hh' : UM P h') : UM P fun ω y => h ω y * h' ω y := by
  refine ⟨hh.meas.mul hh'.meas, fun p => ?_⟩
  obtain ⟨C, hC⟩ := hh.mom (2 * p)
  obtain ⟨C', hC'⟩ := hh'.mom (2 * p)
  refine ⟨C + C', fun y => ?_⟩
  calc ∫⁻ ω, ‖h ω y * h' ω y‖ₑ ^ p ∂P ≤ ∫⁻ ω, (‖h ω y‖ₑ ^ (2 * p) + ‖h' ω y‖ₑ ^ (2 * p)) ∂P := by
        refine lintegral_mono fun ω => ?_
        simp only [enorm_mul]
        rcases le_total ‖h ω y‖ₑ ‖h' ω y‖ₑ with h1 | h1
        · calc (‖h ω y‖ₑ * ‖h' ω y‖ₑ) ^ p ≤ (‖h' ω y‖ₑ * ‖h' ω y‖ₑ) ^ p := by gcongr
            _ = ‖h' ω y‖ₑ ^ (2 * p) := by rw [← pow_two, ← pow_mul]
            _ ≤ _ := le_add_self
        · calc (‖h ω y‖ₑ * ‖h' ω y‖ₑ) ^ p ≤ (‖h ω y‖ₑ * ‖h ω y‖ₑ) ^ p := by gcongr
            _ = ‖h ω y‖ₑ ^ (2 * p) := by rw [← pow_two, ← pow_mul]
            _ ≤ _ := le_self_add
    _ = ∫⁻ ω, ‖h ω y‖ₑ ^ (2 * p) ∂P + ∫⁻ ω, ‖h' ω y‖ₑ ^ (2 * p) ∂P :=
        lintegral_add_left ((hh.meas_at y).enorm.pow_const _) _
    _ ≤ C + C' := add_le_add (hC y) (hC' y)
    _ = _ := by push_cast; rfl

lemma const_mul (hh : UM P h) (c : ℝ) : UM P fun ω y => c * h ω y := (const c).mul hh

lemma neg (hh : UM P h) : UM P fun ω y => -h ω y := by simpa using hh.const_mul (-1)

lemma sub (hh : UM P h) (hh' : UM P h') : UM P fun ω y => h ω y - h' ω y := by
  simpa [sub_eq_add_neg] using hh.add hh'.neg

lemma pow (hh : UM P h) : ∀ n : ℕ, UM P fun ω y => h ω y ^ n
  | 0 => by simpa using const (P := P) 1
  | n + 1 => by simp only [pow_succ]; exact (hh.pow n).mul hh

/-- 乘以 `y` 的有界函数。 -/
lemma mul_fun (hh : UM P h) {w : E3 → ℝ} (hw : BC w) : UM P fun ω y => w y * h ω y := by
  obtain ⟨M, hM⟩ := hw.bd
  exact hh.of_le ((hw.meas.comp measurable_snd).mul hh.meas) (c := M) fun ω y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)

lemma integrable (hh : UM P h) (y : E3) : Integrable (fun ω => h ω y) P := by
  obtain ⟨C, hC⟩ := hh.mom 1
  refine ⟨(hh.meas_at y).aestronglyMeasurable, ?_⟩
  have := hC y
  simp only [pow_one] at this
  exact this.trans_lt ENNReal.coe_lt_top

lemma prod (hh : UM P h) {w : E3 → ℝ} (hw : BC w) :
    Integrable (fun q : Ω × E3 => w q.2 * h q.1 q.2) (P.prod volume) := by
  obtain ⟨C, hC⟩ := hh.mom 1
  have hm : Measurable fun q : Ω × E3 => w q.2 * h q.1 q.2 := (hw.meas.comp measurable_snd).mul hh.meas
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ q, ‖w q.2 * h q.1 q.2‖ₑ ∂(P.prod volume) < ⊤
  rw [lintegral_prod_symm' _ hm.enorm]
  calc ∫⁻ y, ∫⁻ ω, ‖w y * h ω y‖ₑ ∂P ≤ ∫⁻ y, C * ‖w y‖ₑ := by
        refine lintegral_mono fun y => ?_
        simp only [enorm_mul]
        rw [lintegral_const_mul _ (hh.meas_at y).enorm, mul_comm]
        gcongr
        have := hC y
        simpa only [pow_one] using this
    _ = C * ∫⁻ y, ‖w y‖ₑ := lintegral_const_mul _ hw.meas.enorm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hw.integrable.2

/-- 交换期望与 `y` 的积分。 -/
lemma swap (hh : UM P h) {w : E3 → ℝ} (hw : BC w) :
    ∫ ω, (∫ y, w y * h ω y) ∂P = ∫ y, w y * ∫ ω, h ω y ∂P := by
  rw [integral_integral_swap (hh.prod hw)]
  simp only [integral_const_mul]

lemma int_int (hh : UM P h) {w : E3 → ℝ} (hw : BC w) : Integrable (fun ω => ∫ y, w y * h ω y) P :=
  (hh.prod hw).integral_prod_left

lemma int_E (hh : UM P h) {w : E3 → ℝ} (hw : BC w) : Integrable (fun y => w y * ∫ ω, h ω y ∂P) volume := by
  have := (hh.prod hw).integral_prod_right
  simpa only [integral_const_mul] using this

/-- 期望对 `y` 一致有界。 -/
lemma bd_E (hh : UM P h) : ∃ M, ∀ y, |∫ ω, h ω y ∂P| ≤ M := by
  obtain ⟨C, hC⟩ := hh.mom 1
  refine ⟨C, fun y => ?_⟩
  have h1 : ‖∫ ω, h ω y ∂P‖ₑ ≤ C := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simpa only [pow_one] using hC y
  rw [← Real.norm_eq_abs, ← coe_nnnorm]
  exact_mod_cast (show ‖∫ ω, h ω y ∂P‖₊ ≤ C by rw [← ENNReal.coe_le_coe]; exact h1)

lemma congr (hh : UM P h) (e : ∀ ω y, h' ω y = h ω y) : UM P h' := by
  have : h' = h := by funext ω y; exact e ω y
  rwa [this]

end UM

/-- 中心高斯变量，方差 `≤ c`：指数的各阶矩一致有界，从而各阶矩一致有界。 -/
theorem UM.exp_gauss {X : Ω → E3 → ℝ} (hm : Measurable (Function.uncurry X)) (hg : ∀ y, HasGaussianLaw (fun ω => X ω y) P)
    (h0 : ∀ y, ∫ ω, X ω y ∂P = 0) {c : ℝ} (hc : ∀ y, ∫ ω, X ω y ^ 2 ∂P ≤ c) (a : ℝ) :
    UM P fun ω y => Real.exp (a * X ω y) := by
  refine ⟨Real.measurable_exp.comp (measurable_const.mul hm), fun p => ⟨(Real.exp (c * (p * a) ^ 2 / 2)).toNNReal, fun y => ?_⟩⟩
  have hmy : Measurable fun ω => X ω y := hm.comp (measurable_id.prodMk measurable_const)
  have h1 : ∀ ω, ‖Real.exp (a * X ω y)‖ₑ ^ p = ENNReal.ofReal (Real.exp ((p * a) * X ω y)) := fun ω => by
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; ring
  simp only [h1]
  have hlaw := (hg y).map_eq_gaussianReal
  rw [h0 y] at hlaw
  have hi : Integrable (fun ω => Real.exp ((p * a) * X ω y)) P := by
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[fun ω => X ω y; P].toNNReal) (p * a)
    rw [← hlaw] at h2
    exact (integrable_map_measure (by fun_prop) hmy.aemeasurable).1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mgf_gaussianReal hlaw (p * a)
  rw [mgf] at h3
  rw [h3]
  refine Real.exp_le_exp.2 ?_
  rw [zero_mul, zero_add, Real.coe_toNNReal _ (variance_nonneg _ _)]
  have h4 : Var[fun ω => X ω y; P] = ∫ ω, X ω y ^ 2 ∂P := by
    rw [variance_eq_integral hmy.aemeasurable, h0 y]; simp
  rw [h4]
  have := mul_le_mul_of_nonneg_right (hc y) (sq_nonneg ((p : ℝ) * a))
  linarith

theorem UM.gauss {X : Ω → E3 → ℝ} (hm : Measurable (Function.uncurry X)) (hg : ∀ y, HasGaussianLaw (fun ω => X ω y) P)
    (h0 : ∀ y, ∫ ω, X ω y ∂P = 0) {c : ℝ} (hc : ∀ y, ∫ ω, X ω y ^ 2 ∂P ≤ c) : UM P X := by
  refine ((UM.exp_gauss hm hg h0 hc 1).add (UM.exp_gauss hm hg h0 hc (-1))).of_le hm (c := 1) fun ω y => ?_
  have h1 := Real.add_one_le_exp (X ω y)
  have h2 := Real.add_one_le_exp (-X ω y)
  have h3 := Real.exp_pos (X ω y)
  have h4 := Real.exp_pos (-X ω y)
  have e1 : (1 : ℝ) * X ω y = X ω y := one_mul _
  have e2 : (-1 : ℝ) * X ω y = -X ω y := by ring
  simp only [e1, e2, one_mul]
  rw [abs_of_pos (a := Real.exp _ + Real.exp _) (by positivity)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Ward1

end ConformalPhi4
