/-
引理 14.1(a)(b)(d)：磨光后的协方差的有限程分解。

`p = 2Δ`，`P_{s,t}(x) = ∫_s^t τ^{p-1} u(τ x) dτ`，`C = P_{0,1}`，`Γ = P_{1/L,1}`，
`C_k = C * w_k`，`Γ_k = Γ * w_k`，`w_k` 是 `w` 压缩到尺度 `s = L^{-k}`；卷积写成 `∫ w(y) f(x - s y) dy`。
-/
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Cov141

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 二阶差分。 -/
def d2 (f : E → ℝ) (a z : E) : ℝ := f (z + a) + f (z - a) - 2 * f z

/-- 一阶差分。 -/
def dh (a : E) (f : E → ℝ) (z : E) : ℝ := f (z + a) - f z

lemma d2_eq (f : E → ℝ) (a z : E) : d2 f a z = dh a (dh a f) (z - a) := by
  simp only [d2, dh, sub_add_cancel]; ring

lemma d2_d2 (f : E → ℝ) (a b z : E) : d2 (d2 f a) b z = dh b (dh b (dh a (dh a f))) (z - b - a) := by
  obtain ⟨c, rfl⟩ : ∃ c, z = c + b + a := ⟨z - b - a, by abel⟩
  have e0 : c + b + a - b - a = c := by abel
  rw [e0]
  simp only [d2, dh]
  have e5 : c + b + a - a = c + b := by abel
  have e6 : c + b + a + b = c + b + b + a := by abel
  have e7 : c + b + a - b = c + a := by abel
  have e8 : c + b + b + a - a = c + b + b := by abel
  have e4 : c + a - a = c := by abel
  rw [e5, e6, e7, e8, e4]
  ring

/-- 差分把导数的阶降一阶，换来一个 `‖a‖`。 -/
lemma dh_bd {f : E → ℝ} {n : ℕ} {K : ℝ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f)
    (hK : ∀ x, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ K) (a x : E) :
    ‖iteratedFDeriv ℝ n (dh a f) x‖ ≤ K * ‖a‖ := by
  have hn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
  have h1 : iteratedFDeriv ℝ n (dh a f) x = iteratedFDeriv ℝ n f (x + a) - iteratedFDeriv ℝ n f x := by
    have h2 : ContDiff ℝ n fun z => f (z + a) := hn.comp (contDiff_id.add contDiff_const)
    have h3 := iteratedFDeriv_sub_apply (x := x) h2.contDiffAt hn.contDiffAt
    rw [iteratedFDeriv_comp_add_right] at h3
    exact h3
  rw [h1]
  have h4 : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have h5 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ n f) (C := K)
    (fun x _ => h4 x) (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact hK x) (mem_univ x) (mem_univ (x + a))
  simpa using h5

lemma dh_contDiff {f : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (a : E) : ContDiff ℝ n (dh a f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

/-- 对 `u` 的要求。 -/
structure UOk (u : E → ℝ) (K : ℝ) : Prop where
  cont : Continuous u
  even : ∀ x, u (-x) = u x
  supp : ∀ x, 1 / 2 ≤ ‖x‖ → u x = 0
  bd : ∀ x, |u x| ≤ K
  bd2 : ∀ a z, |d2 u a z| ≤ K * ‖a‖ ^ 2
  bd4 : ∀ a b z, |d2 (d2 u a) b z| ≤ K * ‖a‖ ^ 2 * ‖b‖ ^ 2

/-- 偶的 `C_c^∞` 函数满足要求。 -/
theorem uOk_of_smooth {u : E → ℝ} (hu : ContDiff ℝ 4 u) (hc : HasCompactSupport u) (he : ∀ x, u (-x) = u x)
    (hs : ∀ x, 1 / 2 ≤ ‖x‖ → u x = 0) : ∃ K, 0 ≤ K ∧ UOk u K := by
  have hb : ∀ n : ℕ, n ≤ 4 → ∃ K, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ K := fun n hn =>
    (hu.continuous_iteratedFDeriv (by exact_mod_cast hn)).bounded_above_of_compact_support (hc.iteratedFDeriv n)
  obtain ⟨K0, h0⟩ := hb 0 (by norm_num)
  obtain ⟨K2, h2⟩ := hb 2 (by norm_num)
  obtain ⟨K4, h4⟩ := hb 4 le_rfl
  have z : ∀ {f : E → ℝ} {x : E} {C : ℝ}, ‖iteratedFDeriv ℝ 0 f x‖ ≤ C → |f x| ≤ C := by
    intro f x C h; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  refine ⟨|K0| + |K2| + |K4|, by positivity, hu.continuous, he, hs, fun x => ?_, fun a x => ?_, fun a b x => ?_⟩
  · have := z (h0 x); have := le_abs_self K0; have := abs_nonneg K2; have := abs_nonneg K4; linarith
  · rw [d2_eq]
    have u2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_num)
    have u1 : ContDiff ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_num)
    have e := z (dh_bd (dh_contDiff u1 a) (dh_bd u2 h2 a) a (x - a))
    refine e.trans ?_
    have := le_abs_self K2; have := abs_nonneg K0; have := abs_nonneg K4
    have h3 : 0 ≤ ‖a‖ ^ 2 := by positivity
    nlinarith
  · rw [d2_d2]
    have v4 : ContDiff ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_num)
    have v3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_num)
    have v2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_num)
    have v1 : ContDiff ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_num)
    have s1 := dh_bd v4 h4 a
    have s2 := dh_bd (dh_contDiff v3 a) s1 a
    have s3 := dh_bd (dh_contDiff (dh_contDiff v2 a) a) s2 b
    have s4 := z (dh_bd (dh_contDiff (dh_contDiff (dh_contDiff v1 a) a) b) s3 b (x - b - a))
    refine s4.trans ?_
    have := le_abs_self K4; have := abs_nonneg K0; have := abs_nonneg K2
    have h3 : 0 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by positivity
    nlinarith

/-- `P_{s,t}(x) = ∫_s^t τ^{p-1} u(τ x) dτ`，`p = 2Δ`。 -/
noncomputable def PU (p : ℝ) (u : E → ℝ) (s t : ℝ) (x : E) : ℝ := ∫ τ in s..t, τ ^ (p - 1) * u (τ • x)

section PU

variable {u : E → ℝ} {K p : ℝ}

lemma cont_int (hp : 1 ≤ p) (hu : Continuous u) (x : E) : Continuous fun τ : ℝ => τ ^ (p - 1) * u (τ • x) :=
  (Real.continuous_rpow_const (by linarith)).mul (hu.comp (continuous_id.smul continuous_const))

lemma PU_cont (hp : 1 ≤ p) (hu : Continuous u) (s t : ℝ) : Continuous (PU p u s t) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ s t
  exact ((Real.continuous_rpow_const (by linarith)).comp continuous_snd).mul
    (hu.comp (continuous_snd.smul continuous_fst))

lemma PU_add (hp : 1 ≤ p) (hu : Continuous u) (r s t : ℝ) (x : E) :
    PU p u r s x + PU p u s t x = PU p u r t x :=
  intervalIntegral.integral_add_adjacent_intervals ((cont_int hp hu x).intervalIntegrable _ _)
    ((cont_int hp hu x).intervalIntegrable _ _)

/-- 标度关系。 -/
lemma PU_scale {l : ℝ} (hl : 0 < l) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    l ^ (-p) * PU p u s t (l⁻¹ • x) = PU p u (s / l) (t / l) x := by
  have h1 : PU p u s t (l⁻¹ • x) = ∫ τ in s..t, l ^ (p - 1) * ((τ / l) ^ (p - 1) * u ((τ / l) • x)) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hst] at hτ
    have h0 : 0 ≤ τ := hs.trans hτ.1
    have h2 : 0 < l ^ (p - 1) := Real.rpow_pos_of_pos hl _
    beta_reduce
    rw [Real.div_rpow h0 hl.le, smul_smul, div_eq_mul_inv]
    field_simp
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun τ : ℝ => τ ^ (p - 1) * u (τ • x)) hl.ne', smul_eq_mul, ← mul_assoc,
    ← mul_assoc]
  have h3 : l ^ (-p) * l ^ (p - 1) * l = 1 := by
    rw [← Real.rpow_add hl, ← Real.rpow_add_one hl.ne']
    have : -p + (p - 1) + 1 = 0 := by ring
    rw [this, Real.rpow_zero]
  rw [h3, one_mul]; rfl

lemma int_le (hp : 1 ≤ p) {F : ℝ → ℝ} (h : ∀ τ ∈ Icc (0 : ℝ) 1, |F τ| ≤ K) :
    |∫ τ in (0 : ℝ)..1, τ ^ (p - 1) * F τ| ≤ K := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := K)
    (f := fun τ => τ ^ (p - 1) * F τ) fun τ hτ => by
      rw [uIoc_of_le zero_le_one] at hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
      have h2 := h τ ⟨hτ.1.le, hτ.2⟩
      have h3 : τ ^ (p - 1) ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by linarith)
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h2
  simpa using h1

variable (h : UOk u K)
include h

lemma PU_even (s t : ℝ) (x : E) : PU p u s t (-x) = PU p u s t x := by
  simp only [PU, smul_neg, h.even]

lemma UOk.K0 : 0 ≤ K := (abs_nonneg _).trans (h.bd 0)

lemma C_bd (hp : 1 ≤ p) (x : E) : |PU p u 0 1 x| ≤ K :=
  int_le hp fun _ _ => h.bd _

lemma C_d2 (hp : 1 ≤ p) (a x : E) : d2 (PU p u 0 1) a x = ∫ τ in (0 : ℝ)..1, τ ^ (p - 1) * d2 u (τ • a) (τ • x) := by
  have c := fun x => (cont_int hp h.cont x).intervalIntegrable (μ := volume) 0 1
  simp only [d2, PU]
  rw [← intervalIntegral.integral_add (c _) (c _), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((c _).add (c _)) ((c _).const_mul 2)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [smul_add, smul_sub]; ring

lemma d2_cont (a x : E) : Continuous fun τ : ℝ => d2 u (τ • a) (τ • x) := by
  have := h.cont
  unfold d2; fun_prop

lemma C_bd2 (hp : 1 ≤ p) (a x : E) : |d2 (PU p u 0 1) a x| ≤ K * ‖a‖ ^ 2 := by
  rw [C_d2 h hp]
  refine int_le hp fun τ hτ => (h.bd2 _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  have h1 : τ * ‖a‖ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg a) hτ.2
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hτ.1 (norm_nonneg a)) h1 2) h.K0

lemma C_bd4 (hp : 1 ≤ p) (a b x : E) : |d2 (d2 (PU p u 0 1) a) b x| ≤ K * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have c : ∀ x, IntervalIntegrable (fun τ : ℝ => τ ^ (p - 1) * d2 u (τ • a) (τ • x)) volume 0 1 := fun x =>
    ((Real.continuous_rpow_const (by linarith)).mul (d2_cont h a x)).intervalIntegrable _ _
  have e : d2 (d2 (PU p u 0 1) a) b x =
      ∫ τ in (0 : ℝ)..1, τ ^ (p - 1) * d2 (d2 u (τ • a)) (τ • b) (τ • x) := by
    rw [d2, C_d2 h hp, C_d2 h hp, C_d2 h hp,
      ← intervalIntegral.integral_add (c _) (c _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((c _).add (c _)) ((c _).const_mul 2)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [d2, smul_add, smul_sub]; ring
  rw [e]
  refine int_le hp fun τ hτ => (h.bd4 _ _ _).trans ?_
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    have h1 : τ * ‖a‖ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg a) hτ.2
    have h2 : τ * ‖b‖ ≤ ‖b‖ := mul_le_of_le_one_left (norm_nonneg b) hτ.2
    have h3 := pow_le_pow_left₀ (mul_nonneg hτ.1 (norm_nonneg a)) h1 2
    have h4 := pow_le_pow_left₀ (mul_nonneg hτ.1 (norm_nonneg b)) h2 2
    have h0 := h.K0
    gcongr

/-- 有限程：`τ ≥ s`、`‖τ x‖ ≥ 1/2` 时为零。 -/
lemma PU_zero {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : E} (hx : 1 / 2 ≤ s * ‖x‖) : PU p u s t x = 0 := by
  have h1 : PU p u s t x = ∫ _τ in s..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hst] at hτ
    beta_reduce
    rw [h.supp _ ?_, mul_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs.trans hτ.1)]
    exact hx.trans (mul_le_mul_of_nonneg_right hτ.1 (norm_nonneg x))
  rw [h1, intervalIntegral.integral_zero]

end PU

section conv

variable [MeasurableSpace E] [BorelSpace E]

/-- `f * w_s`，`w_s(y) = s^{-d} w(y/s)`。 -/
noncomputable def sm (μ : Measure E) (w : E → ℝ) (s : ℝ) (f : E → ℝ) (x : E) : ℝ := ∫ y, w y * f (x - s • y) ∂μ

/-- 对 `w = ρ⁽⁰⁾ * ρ⁽⁰⁾` 的要求。 -/
structure WOk (μ : Measure E) (w : E → ℝ) (W : ℝ) : Prop where
  cont : Continuous w
  even : ∀ x, w (-x) = w x
  supp : ∀ x, 1 / 8 < ‖x‖ → w x = 0
  int1 : ∫ y, w y ∂μ = 1
  mass : ∫ y, |w y| ∂μ ≤ W

variable {μ : Measure E} [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {w : E → ℝ} {W : ℝ} (hw : WOk μ w W)
include hw

lemma WOk.comp : HasCompactSupport w := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (1 / 8)) fun x hx => hw.supp x ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx

lemma WOk.integ {f : E → ℝ} (hf : Continuous f) : Integrable (fun y => w y * f y) μ :=
  (hw.cont.mul hf).integrable_of_hasCompactSupport hw.comp.mul_right

lemma WOk.integ' {f : E → ℝ} (hf : Continuous f) (s : ℝ) (x : E) : Integrable (fun y => w y * f (x - s • y)) μ :=
  hw.integ (f := fun y => f (x - s • y)) (by fun_prop)

lemma WOk.W0 : 0 ≤ W := (integral_nonneg fun _ => abs_nonneg _).trans hw.mass

lemma WOk.int_le {F : E → ℝ} {B : ℝ} (hB : ∀ y, ‖y‖ ≤ 1 / 8 → |F y| ≤ B) (hB0 : 0 ≤ B) :
    |∫ y, w y * F y ∂μ| ≤ W * B := by
  have h1 : Integrable (fun y => |w y|) μ := (hw.cont.integrable_of_hasCompactSupport hw.comp).abs
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h1.mul_const B) (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : ‖y‖ ≤ 1 / 8
    · exact mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg _)
    · rw [hw.supp y (not_le.1 hy)]; simp
  · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hw.mass hB0

lemma sm_add {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (s : ℝ) (x : E) :
    sm μ w s (fun x => f x + g x) x = sm μ w s f x + sm μ w s g x := by
  rw [sm, sm, sm, ← integral_add (hw.integ' hf s x) (hw.integ' hg s x)]
  simp only [mul_add]

lemma sm_cont {f : E → ℝ} (hf : Continuous f) (s : ℝ) : Continuous (sm μ w s f) := by
  have h1 : sm μ w s f = fun x => ∫ y in Metric.closedBall (0 : E) (1 / 8), w y * f (x - s • y) ∂μ := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hw.supp y hy, zero_mul]
  rw [h1]
  have hc := hw.cont
  exact continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _)

lemma sm_neg (s : ℝ) (f : E → ℝ) (x : E) : ∫ y, w y * f (x + s • y) ∂μ = sm μ w s f x := by
  rw [sm, ← integral_neg_eq_self (fun y => w y * f (x - s • y)) μ]
  simp only [hw.even, smul_neg, sub_neg_eq_add]

/-- `f * w_s - f = ½ ∫ w(y) δ²_{s y} f dy`。 -/
lemma sm_sub {f : E → ℝ} (hf : Continuous f) (s : ℝ) (x : E) :
    sm μ w s f x - f x = 1 / 2 * ∫ y, w y * d2 f (s • y) x ∂μ := by
  have i1 := hw.integ (f := fun y => f (x + s • y)) (by fun_prop)
  have i2 := hw.integ' hf s x
  have i3 := hw.integ (f := fun _ => 2 * f x) continuous_const
  have e : ∫ y, w y * d2 f (s • y) x ∂μ = ∫ y, (w y * f (x + s • y) + w y * f (x - s • y)) - w y * (2 * f x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [d2]; ring
  rw [e, integral_sub (f := fun y => w y * f (x + s • y) + w y * f (x - s • y)) (i1.add i2) i3, integral_add i1 i2, sm_neg hw, integral_mul_const, hw.int1]
  change _ = 1 / 2 * (sm μ w s f x + sm μ w s f x - 1 * (2 * f x))
  ring

lemma sm_even {f : E → ℝ} (hf : ∀ x, f (-x) = f x) (s : ℝ) (x : E) : sm μ w s f (-x) = sm μ w s f x := by
  rw [← sm_neg hw s f x, sm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [show -x - s • y = -(x + s • y) by abel, hf]

end conv

section main

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
  {u w : E → ℝ} {K W p : ℝ}

/-- `Γ_k`、`C_k`，`s = L^{-k}`，`k ≥ 1`。 -/
noncomputable def Ck (μ : Measure E) (p : ℝ) (u w : E → ℝ) (s : ℝ) : E → ℝ := sm μ w s (PU p u 0 1)
noncomputable def Gk (μ : Measure E) (p : ℝ) (u w : E → ℝ) (L s : ℝ) : E → ℝ := sm μ w s (PU p u (1 / L) 1)

variable (hu : UOk u K) (hw : WOk μ w W) (hp : 1 ≤ p)
include hu hw hp

/-- **引理 14.1(a)**，`k ≥ 1`：`C_k(x) = Γ_k(x) + L^{-2Δ} C_{k+1}(x/L)`。 -/
theorem lemma_14_1_a {L : ℝ} (hL : 0 < L) (s : ℝ) (x : E) :
    Ck μ p u w s x = Gk μ p u w L s x + L ^ (-p) * Ck μ p u w (s / L) (L⁻¹ • x) := by
  have h1 : PU p u 0 1 = fun x => PU p u (1 / L) 1 x + L ^ (-p) * PU p u 0 1 (L⁻¹ • x) := by
    funext z
    rw [PU_scale hL le_rfl zero_le_one, zero_div, add_comm]
    exact (PU_add hp hu.cont _ _ _ z).symm
  have c0 := PU_cont hp hu.cont 0 1
  have h2 : Ck μ p u w s x = sm μ w s (fun x => PU p u (1 / L) 1 x + L ^ (-p) * PU p u 0 1 (L⁻¹ • x)) x := by
    rw [← h1]; rfl
  rw [h2, sm_add hw (PU_cont hp hu.cont _ _) (by fun_prop)]
  congr 1
  rw [sm, Ck, sm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [smul_sub, smul_smul, div_eq_inv_mul]
  ring

/-- 没有磨光的情形（`u` 的流）：`C(x) = Γ(x) + L^{-2Δ} C(x/L)`。 -/
theorem split_u {L : ℝ} (hL : 0 < L) (x : E) :
    PU p u 0 1 x = PU p u (1 / L) 1 x + L ^ (-p) * PU p u 0 1 (L⁻¹ • x) := by
  rw [PU_scale hL le_rfl zero_le_one, zero_div, add_comm]
  exact (PU_add hp hu.cont _ _ _ x).symm

/-- **引理 14.1(b)**，有限程：`‖x‖ ≥ L/2 + 1/8` 时 `Γ_k(x) = 0`。 -/
theorem lemma_14_1_b {L s : ℝ} (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x : E} (hx : L / 2 + 1 / 8 ≤ ‖x‖) :
    Gk μ p u w L s x = 0 := by
  have hL0 : 0 < L := by linarith
  rw [Gk, sm]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ 1 / 8
  · have h1 : L / 2 ≤ ‖x - s • y‖ := by
      have h2 := norm_sub_norm_le x (s • y)
      have h3 : ‖s • y‖ ≤ 1 / 8 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        exact (mul_le_of_le_one_left (norm_nonneg y) hs1).trans hy
      linarith
    have h4 : PU p u (1 / L) 1 (x - s • y) = 0 := by
      refine PU_zero hu (by positivity) ((div_le_one hL0).2 hL) ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL0]; linarith
    simp only [h4, mul_zero, Pi.zero_apply]
  · simp only [hw.supp y (not_le.1 hy), zero_mul, Pi.zero_apply]

omit hw in
lemma u_range {L : ℝ} (hL : 1 ≤ L) {x : E} (hx : L / 2 ≤ ‖x‖) : PU p u (1 / L) 1 x = 0 := by
  have hL0 : 0 < L := by linarith
  refine PU_zero hu (by positivity) ((div_le_one hL0).2 hL) ?_
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL0]; linarith

/-- `‖x‖ ≥ 1` 时 `L^{2Δ} C_k(L x) = C_{k+1}(x)`：`v_k^{(p)}` 支在 `‖x‖ < 1`。 -/
theorem Ck_range {L s : ℝ} (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x : E} (hx : 1 ≤ ‖x‖) :
    L ^ p * Ck μ p u w s (L • x) = Ck μ p u w (s / L) x := by
  have hL0 : 0 < L := by linarith
  rw [lemma_14_1_a hu hw hp hL0, lemma_14_1_b hu hw hp hL hs0 hs1, zero_add, inv_smul_smul₀ hL0.ne', ← mul_assoc,
    ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL0]
  nlinarith

omit hw in
theorem C_range {L : ℝ} (hL : 1 ≤ L) {x : E} (hx : 1 ≤ ‖x‖) :
    L ^ p * PU p u 0 1 (L • x) = PU p u 0 1 x := by
  have hL0 : 0 < L := by linarith
  have h1 : PU p u 0 1 (L • x) = PU p u (1 / L) 1 (L • x) + L ^ (-p) * PU p u 0 1 (L⁻¹ • L • x) := by
    rw [PU_scale hL0 le_rfl zero_le_one, zero_div, add_comm]
    exact (PU_add hp hu.cont _ _ _ _).symm
  rw [h1, u_range hu hp hL, zero_add, inv_smul_smul₀ hL0.ne', ← mul_assoc,
    ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL0]
  nlinarith

/-- **引理 14.1(d)**，零阶：`|C_k - C| ≤ K W s²`。 -/
theorem lemma_14_1_d0 (s : ℝ) (x : E) : |Ck μ p u w s x - PU p u 0 1 x| ≤ K * W * s ^ 2 := by
  have hK := hu.K0
  have hW := hw.W0
  rw [Ck, sm_sub hw (PU_cont hp hu.cont 0 1), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := hw.int_le (F := fun y => d2 (PU p u 0 1) (s • y) x) (B := K * s ^ 2) (fun y hy => by
    refine (C_bd2 hu hp _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) (hy.trans (by norm_num))
    nlinarith [sq_nonneg s]) (by positivity)
  have h2 : 0 ≤ K * W * s ^ 2 := by positivity
  linarith

/-- **引理 14.1(d)**，二阶差分：`|(C_k(0) - C_k(x)) - (C(0) - C(x))| ≤ K W s² ‖x‖²`。 -/
theorem lemma_14_1_d2 (s : ℝ) (x : E) :
    |(Ck μ p u w s 0 - Ck μ p u w s x) - (PU p u 0 1 0 - PU p u 0 1 x)| ≤ K * W * s ^ 2 * ‖x‖ ^ 2 := by
  have hK := hu.K0
  have hW := hw.W0
  have c0 := PU_cont hp hu.cont (u := u) 0 1
  set D : E → ℝ := fun x => Ck μ p u w s x - PU p u 0 1 x with hD
  have hDe : ∀ x, D (-x) = D x := fun x => by
    simp only [hD]; rw [Ck, sm_even hw (PU_even hu 0 1), PU_even hu]
  have hD2 : d2 D x 0 = 1 / 2 * ∫ y, w y * d2 (d2 (PU p u 0 1) (s • y)) x 0 ∂μ := by
    have e : ∀ z, D z = 1 / 2 * ∫ y, w y * d2 (PU p u 0 1) (s • y) z ∂μ := fun z => sm_sub hw c0 s z
    have i : ∀ z, Integrable (fun y => w y * d2 (PU p u 0 1) (s • y) z) μ := fun z =>
      hw.integ (f := fun y => d2 (PU p u 0 1) (s • y) z) (by unfold d2; fun_prop)
    rw [d2, e, e, e]
    have e2 : ∫ y, w y * d2 (d2 (PU p u 0 1) (s • y)) x 0 ∂μ =
        ∫ y, w y * d2 (PU p u 0 1) (s • y) (0 + x) ∂μ + ∫ y, w y * d2 (PU p u 0 1) (s • y) (0 - x) ∂μ -
          2 * ∫ y, w y * d2 (PU p u 0 1) (s • y) 0 ∂μ := by
      rw [← integral_add (i _) (i _), ← integral_const_mul, ← integral_sub (f := fun y =>
        w y * d2 (PU p u 0 1) (s • y) (0 + x) + w y * d2 (PU p u 0 1) (s • y) (0 - x)) ((i _).add (i _)) ((i _).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [d2]; ring
    rw [e2]; ring
  have h1 : (Ck μ p u w s 0 - Ck μ p u w s x) - (PU p u 0 1 0 - PU p u 0 1 x) = -(1 / 2 * d2 D x 0) := by
    rw [d2, zero_add, zero_sub, hDe]; simp only [hD]; ring
  rw [h1, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hD2, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 := hw.int_le (F := fun y => d2 (d2 (PU p u 0 1) (s • y)) x 0) (B := K * s ^ 2 * ‖x‖ ^ 2) (fun y hy => by
    refine (C_bd4 hu hp _ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (by positivity))
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) (hy.trans (by norm_num))
    nlinarith [sq_nonneg s]) (by positivity)
  have h3 : 0 ≤ K * W * s ^ 2 * ‖x‖ ^ 2 := by positivity
  linarith

/-- **引理 14.1(c)** 中用到的两条：`|C_k| ≤ K W`，`|C_k(0) - C_k(x)| ≤ K (1 + W s²) ‖x‖²`。 -/
theorem lemma_14_1_c0 (s : ℝ) (x : E) : |Ck μ p u w s x| ≤ W * K :=
  hw.int_le (fun _ _ => C_bd hu hp _) hu.K0

omit hw in
theorem C_sub_bd (x : E) : |PU p u 0 1 0 - PU p u 0 1 x| ≤ K * ‖x‖ ^ 2 := by
  have h1 := C_bd2 hu hp x 0
  rw [d2, zero_add, zero_sub, PU_even hu] at h1
  have h2 : PU p u 0 1 0 - PU p u 0 1 x = -(1 / 2 * (PU p u 0 1 x + PU p u 0 1 x - 2 * PU p u 0 1 0)) := by ring
  rw [h2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := hu.K0
  have h3 : 0 ≤ K * ‖x‖ ^ 2 := by positivity
  linarith

theorem lemma_14_1_c2 (s : ℝ) (x : E) : |Ck μ p u w s 0 - Ck μ p u w s x| ≤ K * (1 + W * s ^ 2) * ‖x‖ ^ 2 := by
  have h1 := lemma_14_1_d2 hu hw hp s x
  have h2 := C_sub_bd hu hp x
  have h3 : Ck μ p u w s 0 - Ck μ p u w s x = ((Ck μ p u w s 0 - Ck μ p u w s x) - (PU p u 0 1 0 - PU p u 0 1 x)) +
    (PU p u 0 1 0 - PU p u 0 1 x) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

end main

end Cov141

end ConformalPhi4
