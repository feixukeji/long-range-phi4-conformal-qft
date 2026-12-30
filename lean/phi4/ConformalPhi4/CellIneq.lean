/-
§15.2 的一个胞腔的不等式。

文稿用 Föllmer 漂移与 Girsanov 定理。这里改用条件相对熵：对一个胞腔的噪声 `ξ`，条件分布 `f γ`，
`h = ∫ f ln f dγ`。竞争者取 `a ξ + b η + g`，`a² + b² = 1`，`η ~ γ` 是独立的高斯噪声，`g` 是
Cameron–Martin 方向的平移。

* `dv`：Gibbs 变分不等式（Donsker–Varadhan）。
* `GCell`：高斯胞腔：旋转不变与 Cameron–Martin 公式。
* `one_cell`：`-ln ∫ e^{-U} dγ ≤ E[U(aξ + bη + g)] + 2h + |g|²`。
* `one_cell₀`：`a = 0` 时代价只有 `|g|²/2`。
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

lemma mp_int {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {r : A → B}
    (h : MeasurePreserving r μ ν) {F : B → ℝ} (hF : Measurable F) : ∫ p, F (r p) ∂μ = ∫ x, F x ∂ν := by
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

section dv

variable {Y : Type*} [MeasurableSpace Y] {γ : Measure Y} [IsProbabilityMeasure γ]

/-- 相对熵 `∫ f ln f dγ`。 -/
noncomputable def ent (γ : Measure Y) (f : Y → ℝ) : ℝ := ∫ y, f y * Real.log (f y) ∂γ

/-- **Gibbs 变分不等式。** -/
theorem dv {f Ψ : Y → ℝ} (h0 : ∀ y, 0 < f y) (hi : Integrable f γ) (h1 : ∫ y, f y ∂γ = 1)
    (hΨ : Integrable (fun y => f y * Ψ y) γ) (hf : Integrable (fun y => f y * Real.log (f y)) γ)
    (he : Integrable (fun y => Real.exp (-Ψ y)) γ) :
    -Real.log (∫ y, Real.exp (-Ψ y) ∂γ) ≤ ∫ y, f y * Ψ y ∂γ + ent γ f := by
  have hm : 0 < ∫ y, Real.exp (-Ψ y) ∂γ := integral_exp_pos he
  set m := ∫ y, Real.exp (-Ψ y) ∂γ with hmdef
  set c := -Real.log m with hc
  have hpt : ∀ y, f y * (1 + c) - f y * Ψ y - f y * Real.log (f y) ≤ Real.exp (-Ψ y) * m⁻¹ := by
    intro y
    have h2 : Real.exp (-Ψ y) * m⁻¹ = f y * Real.exp (-Ψ y + c - Real.log (f y)) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (h0 y), hc, Real.exp_neg (Real.log m), Real.exp_log hm,
        mul_div_cancel₀ _ (h0 y).ne']
    rw [h2]
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-Ψ y + c - Real.log (f y))) (h0 y).le
    linarith
  have h3 := integral_mono (((hi.mul_const (1 + c)).sub hΨ).sub hf) (he.mul_const m⁻¹) hpt
  have e1 : ∫ y, (((fun y => f y * (1 + c)) - fun y => f y * Ψ y) - fun y => f y * Real.log (f y)) y ∂γ =
      (1 + c) - ∫ y, f y * Ψ y ∂γ - ent γ f := by
    rw [integral_sub' ((hi.mul_const (1 + c)).sub hΨ) hf, integral_sub' (hi.mul_const (1 + c)) hΨ,
      integral_mul_const, h1, one_mul]; rfl
  rw [e1, integral_mul_const, mul_inv_cancel₀ hm.ne'] at h3
  linarith

lemma flog_ge (t : ℝ) (ht : 0 < t) : t - 1 ≤ t * Real.log t := by
  have := Real.one_sub_inv_le_log_of_pos ht
  have h2 := mul_le_mul_of_nonneg_left this ht.le
  rwa [mul_sub, mul_one, mul_inv_cancel₀ ht.ne'] at h2

lemma ent_nonneg {f : Y → ℝ} (h0 : ∀ y, 0 < f y) (hi : Integrable f γ) (h1 : ∫ y, f y ∂γ = 1)
    (hf : Integrable (fun y => f y * Real.log (f y)) γ) : 0 ≤ ent γ f := by
  have := integral_mono (hi.sub (integrable_const 1)) hf fun y => flog_ge (f y) (h0 y)
  rw [integral_sub' hi (integrable_const 1), h1] at this
  simpa [ent] using this

/-- 有界密度的 `f ln f` 可积。 -/
lemma flog_int {f : Y → ℝ} (hm : Measurable f) (h0 : ∀ y, 0 < f y) {M : ℝ} (hM : ∀ y, f y ≤ M) :
    Integrable (fun y => f y * Real.log (f y)) γ := by
  refine Integrable.of_bound (C := 1 + M * |Real.log M|) (hm.mul hm.log).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hMp : 0 < M := (h0 y).trans_le (hM y)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h1 := flog_ge (f y) (h0 y)
    have := h0 y
    have h2 : 0 ≤ M * |Real.log M| := by positivity
    linarith
  · have h1 : f y * Real.log (f y) ≤ M * |Real.log M| := by
      calc f y * Real.log (f y) ≤ f y * |Real.log M| :=
            mul_le_mul_of_nonneg_left ((Real.log_le_log (h0 y) (hM y)).trans (le_abs_self _)) (h0 y).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    linarith

/-- 期望由相对熵与指数矩控制：`E_f F ≤ h + ln E_γ e^F`。 -/
theorem ent_bd {f F : Y → ℝ} (h0 : ∀ y, 0 < f y) (hi : Integrable f γ) (h1 : ∫ y, f y ∂γ = 1)
    (hF : Integrable (fun y => f y * F y) γ) (hf : Integrable (fun y => f y * Real.log (f y)) γ)
    (he : Integrable (fun y => Real.exp (F y)) γ) :
    ∫ y, f y * F y ∂γ ≤ ent γ f + Real.log (∫ y, Real.exp (F y) ∂γ) := by
  have := dv (Ψ := fun y => -F y) h0 hi h1 (by simpa using hF.neg) hf (by simpa using he)
  simp only [neg_neg, mul_neg, integral_neg] at this
  linarith

end dv

/-- 高斯胞腔：噪声空间 `X`，高斯测度 `γ`，Cameron–Martin 空间 `H`。 -/
structure GCell (X H : Type*) [MeasurableSpace X] [AddCommGroup X] [Module ℝ X] [Norm H] where
  γ : Measure X
  prob : IsProbabilityMeasure γ
  /-- 平移的方向 -/
  emb : H → X
  /-- `⟨g, ξ⟩` -/
  lin : H → X → ℝ
  lin_meas : ∀ g, Measurable (lin g)
  /-- 旋转不变 -/
  rot : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → (γ.prod γ).map (fun p => a • p.1 + b • p.2) = γ
  /-- Cameron–Martin 公式 -/
  cm : ∀ (g : H) (F : X → ℝ≥0∞), Measurable F →
    ∫⁻ x, F (x + emb g) ∂γ = ∫⁻ x, F x * ENNReal.ofReal (Real.exp (lin g x - ‖g‖ ^ 2 / 2)) ∂γ
  lin_add : ∀ g, ∀ᵐ x ∂γ, lin g (x + emb g) = lin g x + ‖g‖ ^ 2
  /-- `⟨g, ξ⟩` 是方差为 `|g|²` 的中心高斯变量 -/
  gau : ∀ g (t : ℝ), Integrable (fun x => Real.exp (t * lin g x)) γ ∧
    ∫ x, Real.exp (t * lin g x) ∂γ = Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2)
  mean : ∀ g, Integrable (lin g) γ ∧ ∫ x, lin g x ∂γ = 0

attribute [instance] GCell.prob

namespace GCell

variable {X H : Type*} [MeasurableSpace X] [AddCommGroup X] [Module ℝ X] [Norm H] [MeasurableAdd₂ X]
  [MeasurableConstSMul ℝ X] (G : GCell X H)

/-- 平移后的配分函数：`∫ e^{-U(x+g) - ⟨g,x⟩ - |g|²/2} dγ = ∫ e^{-U} dγ`。 -/
lemma cm_exp (g : H) {U : X → ℝ} (hU : Measurable U) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2)))) ∂G.γ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) ∂G.γ := by
  have hl := G.lin_meas g
  have h1 := G.cm g (fun x => ENNReal.ofReal (Real.exp (-U x - G.lin g x + ‖g‖ ^ 2 / 2))) (by fun_prop)
  have h2 : ∀ x, ENNReal.ofReal (Real.exp (-U x - G.lin g x + ‖g‖ ^ 2 / 2)) *
      ENNReal.ofReal (Real.exp (G.lin g x - ‖g‖ ^ 2 / 2)) = ENNReal.ofReal (Real.exp (-U x)) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [h2] at h1
  rw [← h1]
  refine lintegral_congr_ae ((G.lin_add g).mono fun x hx => ?_)
  simp only [hx]
  congr 2; ring

variable {G}

/-- 一个胞腔的不等式，实值形式。 -/
theorem one_cell_real {f U : X → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 < f x) {M : ℝ} (hM : ∀ x, f x ≤ M)
    (h1 : ∫ x, f x ∂G.γ = 1) (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (g : H)
    (hI : Integrable (fun p : X × X => f p.1 * U (a • p.1 + b • p.2 + G.emb g)) (G.γ.prod G.γ)) :
    -Real.log (∫ x, Real.exp (-U x) ∂G.γ) ≤
      ∫ p : X × X, f p.1 * U (a • p.1 + b • p.2 + G.emb g) ∂(G.γ.prod G.γ) + (2 * ent G.γ f + ‖g‖ ^ 2) := by
  have hl := G.lin_meas g
  have hfi : Integrable f G.γ := Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h0 x)]; exact hM x)
  have hflog := flog_int (γ := G.γ) hfm h0 hM
  set r : X × X → X := fun p => a • p.1 + b • p.2 with hr
  have hrm : Measurable r := (measurable_fst.const_smul a).add (measurable_snd.const_smul b)
  have hmp : MeasurePreserving r (G.γ.prod G.γ) G.γ := ⟨hrm, G.rot a b hab⟩
  have hf1 : MeasurePreserving (Prod.fst : X × X → X) (G.γ.prod G.γ) G.γ := measurePreserving_fst
  -- 乘积空间上的密度
  have k0 : ∀ p : X × X, 0 < f p.1 := fun p => h0 _
  have k1 : Integrable (fun p : X × X => f p.1) (G.γ.prod G.γ) := hf1.integrable_comp_of_integrable hfi
  have k2 : ∫ p : X × X, f p.1 ∂(G.γ.prod G.γ) = 1 := by
    rw [← h1]; exact mp_int hf1 hfm
  have k3 : Integrable (fun p : X × X => f p.1 * Real.log (f p.1)) (G.γ.prod G.γ) :=
    hf1.integrable_comp_of_integrable hflog
  have k4 : ent (G.γ.prod G.γ) (fun p : X × X => f p.1) = ent G.γ f :=
    mp_int hf1 (hfm.mul hfm.log)
  -- 线性项
  have l1 : Integrable (fun p : X × X => G.lin g (r p)) (G.γ.prod G.γ) := hmp.integrable_comp_of_integrable (G.mean g).1
  have l2 : Integrable (fun p : X × X => f p.1 * G.lin g (r p)) (G.γ.prod G.γ) :=
    l1.bdd_mul (c := M) (hfm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (h0 _)]; exact hM _)
  have g1 := G.gau g 1
  simp only [one_mul, one_pow] at g1
  have l3 : Integrable (fun p : X × X => Real.exp (G.lin g (r p))) (G.γ.prod G.γ) :=
    hmp.integrable_comp_of_integrable g1.1
  have l4 : ∫ p : X × X, Real.exp (G.lin g (r p)) ∂(G.γ.prod G.γ) = Real.exp (‖g‖ ^ 2 / 2) := by
    rw [← g1.2]; exact mp_int hmp hl.exp
  have l5 := ent_bd k0 k1 k2 l2 k3 l3
  rw [l4, Real.log_exp, k4] at l5
  -- 变分不等式
  set Ψ : X × X → ℝ := fun p => U (r p + G.emb g) + (G.lin g (r p) + ‖g‖ ^ 2 / 2) with hΨ
  have hUm : Measurable fun x => U (x + G.emb g) := hU.comp (measurable_id.add_const _)
  have hem : Measurable fun x => Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2))) := by fun_prop
  have m1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) ∂G.γ ≤ 1 := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hU0 x)))).trans ?_
    simp
  have m2 : Integrable (fun x => Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2)))) G.γ := by
    refine ⟨hem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le), G.cm_exp g hU]
    exact m1.trans_lt ENNReal.one_lt_top
  have m3 : ∫ x, Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2))) ∂G.γ = ∫ x, Real.exp (-U x) ∂G.γ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hem.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), G.cm_exp g hU]
  have n1 : Integrable (fun p : X × X => f p.1 * Ψ p) (G.γ.prod G.γ) := by
    have := (hI.add l2).add (k1.mul_const (‖g‖ ^ 2 / 2))
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, hΨ, hr]; ring
  have n2 : Integrable (fun p : X × X => Real.exp (-Ψ p)) (G.γ.prod G.γ) := hmp.integrable_comp_of_integrable m2
  have n3 : ∫ p : X × X, Real.exp (-Ψ p) ∂(G.γ.prod G.γ) = ∫ x, Real.exp (-U x) ∂G.γ := by
    rw [← m3]; exact mp_int hmp hem
  have n4 : ∫ p : X × X, f p.1 * Ψ p ∂(G.γ.prod G.γ) =
      ∫ p : X × X, f p.1 * U (r p + G.emb g) ∂(G.γ.prod G.γ) +
        ∫ p : X × X, f p.1 * G.lin g (r p) ∂(G.γ.prod G.γ) + ‖g‖ ^ 2 / 2 := by
    have e1 := integral_add (hI.add l2) (k1.mul_const (‖g‖ ^ 2 / 2))
    have e2 := integral_add hI l2
    rw [integral_mul_const, k2, one_mul] at e1
    simp only [Pi.add_apply] at e1
    rw [e2] at e1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) e1
    simp only [hΨ, hr]; ring
  have key := dv k0 k1 k2 n1 k3 n2
  rw [n3, n4, k4] at key
  linarith

/-- `a = 0` 的情形：代价只有平移的一半。 -/
theorem one_cell_real₀ {U : X → ℝ} (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) (g : H)
    (hI : Integrable (fun x => U (x + G.emb g)) G.γ) :
    -Real.log (∫ x, Real.exp (-U x) ∂G.γ) ≤ ∫ x, U (x + G.emb g) ∂G.γ + ‖g‖ ^ 2 / 2 := by
  have hl := G.lin_meas g
  have hUm : Measurable fun x => U (x + G.emb g) := hU.comp (measurable_id.add_const _)
  have hem : Measurable fun x => Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2))) := by fun_prop
  have m1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) ∂G.γ ≤ 1 := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hU0 x)))).trans ?_
    simp
  have m2 : Integrable (fun x => Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2)))) G.γ := by
    refine ⟨hem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le), G.cm_exp g hU]
    exact m1.trans_lt ENNReal.one_lt_top
  have m3 : ∫ x, Real.exp (-(U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2))) ∂G.γ = ∫ x, Real.exp (-U x) ∂G.γ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hem.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), G.cm_exp g hU]
  have hlc : Integrable (fun x => G.lin g x + ‖g‖ ^ 2 / 2) G.γ := (G.mean g).1.add (integrable_const _)
  have hall : Integrable (fun x => U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2)) G.γ := hI.add hlc
  have key := dv (γ := G.γ) (f := fun _ => 1) (Ψ := fun x => U (x + G.emb g) + (G.lin g x + ‖g‖ ^ 2 / 2))
    (fun _ => one_pos) (integrable_const 1) (by simp) (by simpa using hall) (by simp) m2
  have e0 : ent G.γ (fun _ : X => (1 : ℝ)) = 0 := by simp [ent]
  rw [m3, e0, add_zero] at key
  simp only [one_mul] at key
  rw [integral_add hI hlc, integral_add (G.mean g).1 (integrable_const _), (G.mean g).2] at key
  simpa using key

lemma neglog_nonneg {U : X → ℝ} (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) :
    0 ≤ -Real.log (∫ x, Real.exp (-U x) ∂G.γ) := by
  refine neg_nonneg.2 (Real.log_nonpos (integral_nonneg fun x => (Real.exp_pos _).le) ?_)
  have : ∫ x, Real.exp (-U x) ∂G.γ ≤ ∫ _x, (1 : ℝ) ∂G.γ :=
    integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le) (integrable_const 1)
      (ae_of_all _ fun x => Real.exp_le_one_iff.2 (neg_nonpos.2 (hU0 x)))
  simpa using this

/-- **一个胞腔的不等式**，取值于 `[0, ∞]`。 -/
theorem one_cell {f U : X → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 < f x) {M : ℝ} (hM : ∀ x, f x ≤ M)
    (h1 : ∫ x, f x ∂G.γ = 1) (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (g : H) :
    ENNReal.ofReal (-Real.log (∫ x, Real.exp (-U x) ∂G.γ)) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * U (a • x + b • y + G.emb g)) ∂G.γ ∂G.γ +
        ENNReal.ofReal (2 * ent G.γ f + ‖g‖ ^ 2) := by
  have hUr : Measurable fun p : X × X => f p.1 * U (a • p.1 + b • p.2 + G.emb g) := by
    have h2 : Measurable fun p : X × X => U (a • p.1 + b • p.2 + G.emb g) :=
      hU.comp (((measurable_fst.const_smul a).add (measurable_snd.const_smul b)).add_const _)
    exact (hfm.comp measurable_fst).mul h2
  have hn : ∀ p : X × X, 0 ≤ f p.1 * U (a • p.1 + b • p.2 + G.emb g) := fun p => mul_nonneg (h0 _).le (hU0 _)
  have hfi : Integrable f G.γ := Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h0 x)]; exact hM x)
  have hent := ent_nonneg h0 hfi h1 (flog_int (γ := G.γ) hfm h0 hM)
  have e1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * U (a • x + b • y + G.emb g)) ∂G.γ ∂G.γ =
      ∫⁻ p : X × X, ENNReal.ofReal (f p.1 * U (a • p.1 + b • p.2 + G.emb g)) ∂(G.γ.prod G.γ) := by
    rw [lintegral_prod _ hUr.ennreal_ofReal.aemeasurable]
  rw [e1]
  by_cases ht : ∫⁻ p : X × X, ENNReal.ofReal (f p.1 * U (a • p.1 + b • p.2 + G.emb g)) ∂(G.γ.prod G.γ) = ⊤
  · rw [ht, top_add]; exact le_top
  have hI : Integrable (fun p : X × X => f p.1 * U (a • p.1 + b • p.2 + G.emb g)) (G.γ.prod G.γ) :=
    ⟨hUr.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]; exact lt_top_iff_ne_top.2 ht⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn),
    ← ENNReal.ofReal_add (integral_nonneg hn) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (one_cell_real hfm h0 hM h1 hU hU0 hab g hI)

theorem one_cell₀ {f U : X → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 < f x) (hfi : Integrable f G.γ)
    (h1 : ∫ x, f x ∂G.γ = 1) (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) (g : H) :
    ENNReal.ofReal (-Real.log (∫ x, Real.exp (-U x) ∂G.γ)) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * U ((0 : ℝ) • x + (1 : ℝ) • y + G.emb g)) ∂G.γ ∂G.γ +
        ENNReal.ofReal (‖g‖ ^ 2 / 2) := by
  have hUm : Measurable fun x => U (x + G.emb g) := hU.comp (measurable_id.add_const _)
  have e0 : ∫⁻ x, ENNReal.ofReal (f x) ∂G.γ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x => (h0 x).le), h1, ENNReal.ofReal_one]
  have e1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * U ((0 : ℝ) • x + (1 : ℝ) • y + G.emb g)) ∂G.γ ∂G.γ =
      ∫⁻ y, ENNReal.ofReal (U (y + G.emb g)) ∂G.γ := by
    simp only [zero_smul, one_smul, zero_add]
    have : ∀ x, ∫⁻ y, ENNReal.ofReal (f x * U (y + G.emb g)) ∂G.γ =
        ENNReal.ofReal (f x) * ∫⁻ y, ENNReal.ofReal (U (y + G.emb g)) ∂G.γ := fun x => by
      rw [← lintegral_const_mul _ hUm.ennreal_ofReal]
      exact lintegral_congr fun y => ENNReal.ofReal_mul (h0 x).le
    simp only [this]
    rw [lintegral_mul_const _ hfm.ennreal_ofReal, e0, one_mul]
  rw [e1]
  by_cases ht : ∫⁻ y, ENNReal.ofReal (U (y + G.emb g)) ∂G.γ = ⊤
  · rw [ht, top_add]; exact le_top
  have hI : Integrable (fun y => U (y + G.emb g)) G.γ :=
    ⟨hUm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hU0 _)]; exact lt_top_iff_ne_top.2 ht⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => hU0 _),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => hU0 _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (one_cell_real₀ hU hU0 g hI)

/-- 不作改动时代价就是相对熵。 -/
theorem one_cell₁ {f U : X → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 < f x) {M : ℝ} (hM : ∀ x, f x ≤ M)
    (h1 : ∫ x, f x ∂G.γ = 1) (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) :
    ENNReal.ofReal (-Real.log (∫ x, Real.exp (-U x) ∂G.γ)) ≤
      ∫⁻ x, ENNReal.ofReal (f x * U x) ∂G.γ + ENNReal.ofReal (ent G.γ f) := by
  have hfi : Integrable f G.γ := Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h0 x)]; exact hM x)
  have hfl := flog_int (γ := G.γ) hfm h0 hM
  have hn : ∀ x, 0 ≤ f x * U x := fun x => mul_nonneg (h0 _).le (hU0 _)
  by_cases ht : ∫⁻ x, ENNReal.ofReal (f x * U x) ∂G.γ = ⊤
  · rw [ht, top_add]; exact le_top
  have hI : Integrable (fun x => f x * U x) G.γ :=
    ⟨(hfm.mul hU).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]; exact lt_top_iff_ne_top.2 ht⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn),
    ← ENNReal.ofReal_add (integral_nonneg hn) (ent_nonneg h0 hfi h1 hfl)]
  refine ENNReal.ofReal_le_ofReal (dv h0 hfi h1 hI hfl ?_)
  exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hU0 x)))

end GCell

/-- 一个胞腔的代价：`a` 是保留的比例，`t = |g|` 是平移的大小，`h` 是原来的相对熵。 -/
noncomputable def costf (a t h : ℝ) : ℝ :=
  if a = 1 ∧ t = 0 then h else if a = 0 then t ^ 2 / 2 else 2 * h + t ^ 2

lemma costf_nonneg {a t h : ℝ} (hh : 0 ≤ h) : 0 ≤ costf a t h := by
  unfold costf; split_ifs <;> positivity

lemma costf_le {a t h : ℝ} (hh : 0 ≤ h) : costf a t h ≤ 2 * h + t ^ 2 := by
  unfold costf; split_ifs <;> nlinarith [sq_nonneg t]

/-- 三种情形合起来。 -/
theorem GCell.one_cell_cost {X H : Type*} [MeasurableSpace X] [AddCommGroup X] [Module ℝ X] [Norm H] [MeasurableAdd₂ X]
    [MeasurableConstSMul ℝ X] {G : GCell X H} {f U : X → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 < f x) {M : ℝ}
    (hM : ∀ x, f x ≤ M) (h1 : ∫ x, f x ∂G.γ = 1) (hU : Measurable U) (hU0 : ∀ x, 0 ≤ U x) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hb : a = 0 → b = 1) (g : H) (hg : ‖g‖ = 0 → G.emb g = 0) :
    ENNReal.ofReal (-Real.log (∫ x, Real.exp (-U x) ∂G.γ)) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * U (a • x + b • y + G.emb g)) ∂G.γ ∂G.γ +
        ENNReal.ofReal (costf a ‖g‖ (ent G.γ f)) := by
  have hfi : Integrable f G.γ := Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h0 x)]; exact hM x)
  unfold costf
  split_ifs with h2 h3
  · obtain ⟨rfl, h4⟩ := h2
    have hb0 : b = 0 := by nlinarith
    rw [hg h4, hb0]
    simp only [one_smul, zero_smul, add_zero, lintegral_const, measure_univ, mul_one]
    exact one_cell₁ hfm h0 hM h1 hU hU0
  · rw [h3, hb h3]; exact one_cell₀ hfm h0 hfi h1 hU hU0 g
  · exact one_cell hfm h0 hM h1 hU hU0 hab g

end Reveal

end ConformalPhi4
