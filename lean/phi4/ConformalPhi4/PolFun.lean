/-
多项式被积函数的积分（引理 14.2(b) 的具体泛函 `V`、`Ṽ`、`Q`、`F` 都是这种形式）。

`IsPol Φ`：`Φ : (ι → ℂ) → ℂ` 是实系数多项式。`PI m κ Φ v = ∫ κ(a) Φ(v(a)) dm(a)`，`v(a)` 列出点 `a` 处的
场值、导数、差商与系数。这里证明：沿复直线解析，多项式界，Lipschitz 界。
-/
import ConformalPhi4.JetN
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace PolFun

/-- 实系数多项式。 -/
inductive IsPol {ι : Type*} : ((ι → ℂ) → ℂ) → Prop
  | const (c : ℝ) : IsPol fun _ => (c : ℂ)
  | proj (i : ι) : IsPol fun v => v i
  | add {f g : (ι → ℂ) → ℂ} : IsPol f → IsPol g → IsPol fun v => f v + g v
  | mul {f g : (ι → ℂ) → ℂ} : IsPol f → IsPol g → IsPol fun v => f v * g v

variable {ι : Type*} [Fintype ι] {Φ : (ι → ℂ) → ℂ}

namespace IsPol

lemma neg (h : IsPol Φ) : IsPol fun v => -Φ v := by
  have := (IsPol.const (ι := ι) (-1)).mul h
  simpa using this

lemma sub {f g : (ι → ℂ) → ℂ} (hf : IsPol f) (hg : IsPol g) : IsPol fun v => f v - g v := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pow (h : IsPol Φ) : ∀ n : ℕ, IsPol fun v => Φ v ^ n
  | 0 => by simpa using IsPol.const (ι := ι) 1
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

lemma cont (h : IsPol Φ) : Continuous Φ := by
  induction h with
  | const c => exact continuous_const
  | proj i => exact continuous_apply i
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2

lemma diff (h : IsPol Φ) : Differentiable ℂ Φ := by
  induction h with
  | const c => exact differentiable_const _
  | proj i => exact differentiable_apply i
  | add _ _ h1 h2 => exact h1.fun_add h2
  | mul _ _ h1 h2 => exact h1.fun_mul h2

lemma conj (h : IsPol Φ) (v : ι → ℂ) : Φ (fun i => (starRingEnd ℂ) (v i)) = (starRingEnd ℂ) (Φ v) := by
  induction h with
  | const c => exact (Complex.conj_ofReal c).symm
  | proj i => rfl
  | add _ _ h1 h2 => simp only [h1, h2, map_add]
  | mul _ _ h1 h2 => simp only [h1, h2, map_mul]

/-- 多项式界与 Lipschitz 界。 -/
theorem bds (h : IsPol Φ) : ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ (∀ v, ‖Φ v‖ ≤ C * (1 + ‖v‖) ^ d) ∧
    ∀ v v', ‖Φ v - Φ v'‖ ≤ C * (1 + ‖v‖ + ‖v'‖) ^ d * ‖v - v'‖ := by
  have mono : ∀ {C D B : ℝ} {d e : ℕ}, 0 ≤ C → C ≤ D → d ≤ e → 1 ≤ B → C * B ^ d ≤ D * B ^ e :=
    fun hC hCD hde hB => mul_le_mul hCD (pow_le_pow_right₀ hB hde) (by positivity) (hC.trans hCD)
  have one1 : ∀ v : ι → ℂ, 1 ≤ 1 + ‖v‖ := fun v => by have := norm_nonneg v; linarith
  have one2 : ∀ v v' : ι → ℂ, 1 ≤ 1 + ‖v‖ + ‖v'‖ := fun v v' => by
    have := norm_nonneg v; have := norm_nonneg v'; linarith
  induction h with
  | const c => exact ⟨|c|, 0, abs_nonneg _, fun v => by simp, fun v v' => by simp; positivity⟩
  | proj i => exact ⟨1, 1, zero_le_one, fun v => by
      have := norm_le_pi_norm v i; simp only [one_mul, pow_one]; linarith, fun v v' => by
      have h1 := norm_le_pi_norm (v - v') i
      rw [Pi.sub_apply] at h1
      have h2 := one2 v v'
      rw [one_mul, pow_one]
      nlinarith [norm_nonneg (v - v')]⟩
  | @add f g _ _ h1 h2 =>
    obtain ⟨C, d, hC, b1, l1⟩ := h1
    obtain ⟨D, e, hD, b2, l2⟩ := h2
    refine ⟨C + D, d + e, by positivity, fun v => ?_, fun v v' => ?_⟩
    · have e1 := mono hC le_rfl (Nat.le_add_right d e) (one1 v)
      have e2 := mono hD le_rfl (Nat.le_add_left e d) (one1 v)
      have e3 := norm_add_le (f v) (g v)
      have e4 := b1 v; have e5 := b2 v
      rw [add_mul]; linarith
    · have e1 := mono hC le_rfl (Nat.le_add_right d e) (one2 v v')
      have e2 := mono hD le_rfl (Nat.le_add_left e d) (one2 v v')
      have e3 := norm_add_le (f v - f v') (g v - g v')
      have e4 := (l1 v v').trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
      have e5 := (l2 v v').trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
      rw [show f v + g v - (f v' + g v') = f v - f v' + (g v - g v') by ring, add_mul, add_mul]
      linarith
  | @mul f g _ _ h1 h2 =>
    obtain ⟨C, d, hC, b1, l1⟩ := h1
    obtain ⟨D, e, hD, b2, l2⟩ := h2
    refine ⟨2 * (C * D), d + e, by positivity, fun v => ?_, fun v v' => ?_⟩
    · rw [norm_mul]
      have e1 := mul_le_mul (b1 v) (b2 v) (norm_nonneg _) ((norm_nonneg _).trans (b1 v))
      have e2 : C * (1 + ‖v‖) ^ d * (D * (1 + ‖v‖) ^ e) = C * D * (1 + ‖v‖) ^ (d + e) := by
        rw [pow_add]; ring
      have e3 : 0 ≤ C * D * (1 + ‖v‖) ^ (d + e) := by have := one1 v; positivity
      rw [e2] at e1
      linarith
    · set B := 1 + ‖v‖ + ‖v'‖ with hB
      have hB1 : 1 ≤ B := one2 v v'
      have f1 : ‖f v‖ ≤ C * B ^ d := (b1 v).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by rw [hB]; have := norm_nonneg v'; linarith) d) hC)
      have g1 : ‖g v'‖ ≤ D * B ^ e := (b2 v').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by rw [hB]; have := norm_nonneg v; linarith) e) hD)
      rw [show f v * g v - f v' * g v' = f v * (g v - g v') + (f v - f v') * g v' by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h3 := mul_le_mul f1 (l2 v v') (norm_nonneg _) (by positivity)
      have h4 := mul_le_mul (l1 v v') g1 (norm_nonneg _) (by positivity)
      refine (add_le_add h3 h4).trans (le_of_eq ?_)
      rw [pow_add]; ring

end IsPol

/-! ### 含参积分的解析性 -/

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

/-- 被积函数对参数是整函数、局部一致地受可积函数控制，则积分是整函数。 -/
theorem entire_integral {G : α → ℂ → ℂ} (hm : ∀ z, AEStronglyMeasurable (fun a => G a z) m)
    (hd : ∀ a, Differentiable ℂ (G a))
    (hb : ∀ r : ℝ, ∃ b : α → ℝ, Integrable b m ∧ ∀ᵐ a ∂m, ∀ z, ‖z‖ ≤ r → ‖G a z‖ ≤ b a) :
    Differentiable ℂ fun z => ∫ a, G a z ∂m := by
  intro z₀
  obtain ⟨b, hbi, hb⟩ := hb (‖z₀‖ + 2)
  have hball : ∀ z ∈ Metric.ball z₀ 1, ∀ w ∈ Metric.sphere z 1, ‖w‖ ≤ ‖z₀‖ + 2 := by
    intro z hz w hw
    rw [mem_ball_iff_norm] at hz
    rw [mem_sphere_iff_norm] at hw
    have h1 : w = (w - z) + (z - z₀) + z₀ := by ring
    have h2 := norm_add_le (w - z + (z - z₀)) z₀
    have h3 := norm_add_le (w - z) (z - z₀)
    rw [h1]; linarith
  have hderiv : ∀ᵐ a ∂m, ∀ z ∈ Metric.ball z₀ 1, ‖deriv (G a) z‖ ≤ b a := by
    filter_upwards [hb] with a ha z hz
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := G a) (c := z) (C := b a)
      one_pos (hd a).diffContOnCl fun w hw => ha w (hball z hz w hw)
    simpa using this
  have hmd : AEStronglyMeasurable (fun a => deriv (G a) z₀) m := by
    have h1 : ∀ a, Tendsto (fun k : ℕ => ((1 : ℂ) / ((k : ℂ) + 1))⁻¹ •
        (G a (z₀ + 1 / ((k : ℂ) + 1)) - G a z₀)) atTop (𝓝 (deriv (G a) z₀)) := by
      intro a
      have h2 := (hd a z₀).hasDerivAt.tendsto_slope_zero
      refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
      · have h3 := (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Complex.ofReal_zero] at h3
        refine h3.congr fun k => ?_
        simp only [Function.comp_apply]; push_cast; rfl
      · have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        simp [this]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) a => ((1 : ℂ) / ((k : ℂ) + 1))⁻¹ • (G a (z₀ + 1 / ((k : ℂ) + 1)) - G a z₀))
      (fun k => ((hm (z₀ + 1 / ((k : ℂ) + 1))).sub (hm z₀)).const_smul (((1 : ℂ) / ((k : ℂ) + 1))⁻¹))
      (Eventually.of_forall h1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := m)
    (F := fun z a => G a z) (F' := fun z a => deriv (G a) z) (bound := b)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hm)
    (hbi.mono' (hm z₀) (by filter_upwards [hb] with a ha using ha z₀ (by linarith)))
    hmd hderiv hbi (Eventually.of_forall fun a z _ => (hd a z).hasDerivAt)
  exact h.2.differentiableAt

/-- `∫ κ(a) Φ(v(a)) dm(a)`。 -/
noncomputable def PI (m : Measure α) (κ : α → ℝ) (Φ : (ι → ℂ) → ℂ) (v : α → ι → ℂ) : ℂ :=
  ∫ a, (κ a : ℂ) * Φ (v a) ∂m

variable {κ : α → ℝ}

lemma PI_int (hΦ : IsPol Φ) (hκ : Integrable κ m) (hκ0 : ∀ a, 0 ≤ κ a) {v : α → ι → ℂ}
    (hv : AEStronglyMeasurable v m) {B : ℝ} (hB : ∀ᵐ a ∂m, ‖v a‖ ≤ B) :
    Integrable (fun a => (κ a : ℂ) * Φ (v a)) m := by
  obtain ⟨C, d, hC, hb, _⟩ := hΦ.bds
  refine (hκ.mul_const (C * (1 + |B|) ^ d)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hκ.1).mul (hΦ.cont.comp_aestronglyMeasurable hv)) ?_
  filter_upwards [hB] with a ha
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hκ0 a)]
  refine mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ d) hC)) (hκ0 a)
  have := le_abs_self B; linarith

/-- 沿复直线解析。 -/
theorem PI_entire (hΦ : IsPol Φ) (hκ : Integrable κ m) (hκ0 : ∀ a, 0 ≤ κ a) {v w : α → ι → ℂ}
    (hv : AEStronglyMeasurable v m) (hw : AEStronglyMeasurable w m) {B : ℝ}
    (hvB : ∀ᵐ a ∂m, ‖v a‖ ≤ B) (hwB : ∀ᵐ a ∂m, ‖w a‖ ≤ B) :
    Differentiable ℂ fun z : ℂ => PI m κ Φ fun a => v a + z • w a := by
  obtain ⟨C, d, hC, hb, _⟩ := hΦ.bds
  refine entire_integral (fun z => ?_) (fun a => ?_) fun r => ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hκ.1).mul
      (hΦ.cont.comp_aestronglyMeasurable (hv.add (hw.const_smul z)))
  · exact (hΦ.diff.comp ((differentiable_const _).add (differentiable_id.smul_const _))).const_mul _
  · refine ⟨fun a => κ a * (C * (1 + (|B| + |r| * |B|)) ^ d), hκ.mul_const _, ?_⟩
    filter_upwards [hvB, hwB] with a h1 h2 z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hκ0 a)]
    refine mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ d) hC)) (hκ0 a)
    have h3 := norm_add_le (v a) (z • w a)
    rw [norm_smul] at h3
    have h4 : ‖z‖ * ‖w a‖ ≤ |r| * |B| := mul_le_mul (hz.trans (le_abs_self r)) (h2.trans (le_abs_self B))
      (norm_nonneg _) (abs_nonneg _)
    have := le_abs_self B
    linarith

/-- 多项式界与 Lipschitz 界：`C`、`d` 只依赖 `Φ`。 -/
theorem PI_bds (hΦ : IsPol Φ) : ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
    ∀ {α : Type*} [MeasurableSpace α] (m : Measure α) (κ : α → ℝ), Integrable κ m → (∀ a, 0 ≤ κ a) →
      ∀ (v v' : α → ι → ℂ) (B δ : ℝ), AEStronglyMeasurable v m → AEStronglyMeasurable v' m → 0 ≤ B → 0 ≤ δ →
        (∀ᵐ a ∂m, ‖v a‖ ≤ B) → (∀ᵐ a ∂m, ‖v' a‖ ≤ B) → (∀ᵐ a ∂m, ‖v a - v' a‖ ≤ δ) →
        ‖PI m κ Φ v‖ ≤ (∫ a, κ a ∂m) * (C * (1 + B) ^ d) ∧
        ‖PI m κ Φ v - PI m κ Φ v'‖ ≤ (∫ a, κ a ∂m) * (C * (1 + B) ^ d * δ) := by
  obtain ⟨C, d, hC, hb, hl⟩ := hΦ.bds
  refine ⟨C * 2 ^ d, d, by positivity, ?_⟩
  intro α _ m κ hκ hκ0 v v' B δ hv hv' hB hδ hvB hvB' hvv
  have hBp : (1 + B) ^ d ≤ 2 ^ d * (1 + B) ^ d := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by norm_num))
  constructor
  · rw [PI, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hκ.mul_const _) ?_
    filter_upwards [hvB] with a ha
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hκ0 a)]
    refine mul_le_mul_of_nonneg_left ((hb _).trans ?_) (hκ0 a)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (by linarith) d).trans hBp) hC
  · rw [PI, PI, ← integral_sub (PI_int hΦ hκ hκ0 hv hvB) (PI_int hΦ hκ hκ0 hv' hvB'), ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hκ.mul_const _) ?_
    filter_upwards [hvB, hvB', hvv] with a h1 h2 h3
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hκ0 a)]
    refine mul_le_mul_of_nonneg_left ((hl _ _).trans ?_) (hκ0 a)
    refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC

end PolFun

end ConformalPhi4
