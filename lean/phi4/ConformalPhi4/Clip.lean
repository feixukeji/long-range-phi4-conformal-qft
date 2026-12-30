/-
成对的数 `(a, a')`：`|a|, |a'| ≤ M`，`|a - a'| ≤ M δ`。加、乘、求和、指数、积分。
-/
import ConformalPhi4.QShape

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

/-- 成对的界。 -/
structure Cl (δ M a a' : ℝ) : Prop where
  l : |a| ≤ M
  r : |a'| ≤ M
  d : |a - a'| ≤ M * δ

namespace Cl

variable {δ M N a a' b b' : ℝ}

lemma nn (h : Cl δ M a a') : 0 ≤ M := (abs_nonneg _).trans h.l

lemma mono (hδ : 0 ≤ δ) (h : Cl δ M a a') (hMN : M ≤ N) : Cl δ N a a' :=
  ⟨h.l.trans hMN, h.r.trans hMN, h.d.trans (mul_le_mul_of_nonneg_right hMN hδ)⟩

lemma same (hδ : 0 ≤ δ) (h : |a| ≤ M) : Cl δ M a a :=
  ⟨h, h, by rw [sub_self, abs_zero]; exact mul_nonneg ((abs_nonneg _).trans h) hδ⟩

lemma add (h : Cl δ M a a') (h' : Cl δ N b b') : Cl δ (M + N) (a + b) (a' + b') :=
  ⟨(abs_add_le _ _).trans (add_le_add h.l h'.l), (abs_add_le _ _).trans (add_le_add h.r h'.r), by
    rw [add_sub_add_comm, add_mul]; exact (abs_add_le _ _).trans (add_le_add h.d h'.d)⟩

lemma neg (h : Cl δ M a a') : Cl δ M (-a) (-a') :=
  ⟨by rw [abs_neg]; exact h.l, by rw [abs_neg]; exact h.r, by
    rw [← neg_sub', abs_neg]; exact h.d⟩

lemma sub (h : Cl δ M a a') (h' : Cl δ N b b') : Cl δ (M + N) (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma mul (h : Cl δ M a a') (h' : Cl δ N b b') : Cl δ (2 * (M * N)) (a * b) (a' * b') := by
  have hM := h.nn
  have hN := h'.nn
  have hMN := mul_nonneg hM hN
  have h1 : |a * b| ≤ M * N := by rw [abs_mul]; exact mul_le_mul h.l h'.l (abs_nonneg _) hM
  have h2 : |a' * b'| ≤ M * N := by rw [abs_mul]; exact mul_le_mul h.r h'.r (abs_nonneg _) hM
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul h.d h'.l (abs_nonneg _) ((abs_nonneg _).trans h.d)
  have h4 := mul_le_mul h.r h'.d (abs_nonneg _) hM
  linarith

lemma cmul (hδ : 0 ≤ δ) (c : ℝ) (h : Cl δ M a a') : Cl δ (|c| * M) (c * a) (c * a') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.l (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.r (abs_nonneg _)
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.d (abs_nonneg _)

lemma pow (h : Cl δ M a a') (hδ : 0 ≤ δ) : ∀ n : ℕ, Cl δ ((1 + 2 * M) ^ n) (a ^ n) (a' ^ n)
  | 0 => by simpa using Cl.same (M := 1) (a := 1) hδ (by simp)
  | n + 1 => by
      have h1 := (pow h hδ n).mul h
      rw [pow_succ, pow_succ, pow_succ]
      refine h1.mono hδ ?_
      have := (pow h hδ n).nn
      nlinarith

lemma exp (hδ : 0 ≤ δ) (h : Cl δ M a a') : Cl δ (Real.exp M * (1 + M)) (Real.exp a) (Real.exp a') := by
  have hM := h.nn
  have he := Real.exp_pos M
  have h1 : Real.exp M ≤ Real.exp M * (1 + M) := le_mul_of_one_le_right he.le (by linarith)
  have ha := Real.exp_le_exp.2 (le_of_abs_le h.l)
  have ha' := Real.exp_le_exp.2 (le_of_abs_le h.r)
  refine ⟨by rw [Real.abs_exp]; linarith, by rw [Real.abs_exp]; linarith, ?_⟩
  have h2 := cexp_sub_le (a := (a : ℂ)) (b := (a' : ℂ)) (r := M) (by rw [Complex.ofReal_re]; exact le_of_abs_le h.l)
    (by rw [Complex.ofReal_re]; exact le_of_abs_le h.r)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h.d he.le
  have h4 := mul_nonneg he.le hδ
  nlinarith

lemma sum {β : Type*} (s : Finset β) {a a' : β → ℝ} (h : ∀ i ∈ s, Cl δ M (a i) (a' i)) :
    Cl δ (s.card * M) (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  have hb : ∀ {f : β → ℝ} {K : ℝ}, (∀ i ∈ s, |f i| ≤ K) → |∑ i ∈ s, f i| ≤ s.card * K := fun h => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  refine ⟨hb fun i hi => (h i hi).l, hb fun i hi => (h i hi).r, ?_⟩
  rw [← sum_sub_distrib, mul_assoc]; exact hb fun i hi => (h i hi).d

/-- 有限测度集上的积分。 -/
lemma integral {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m] {f f' : α → ℝ} {V : ℝ}
    (hV : m.real Set.univ ≤ V) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hf : AEStronglyMeasurable f m) (hf' : AEStronglyMeasurable f' m)
    (h : ∀ᵐ x ∂m, Cl δ M (f x) (f' x)) : Cl δ (V * M) (∫ x, f x ∂m) (∫ x, f' x ∂m) := by
  have hb : ∀ {f : α → ℝ} {K : ℝ}, 0 ≤ K → (∀ᵐ x ∂m, |f x| ≤ K) → |∫ x, f x ∂m| ≤ V * K := by
    intro f K hK h
    have h1 := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := K) h
    rw [Real.norm_eq_abs, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hV hK)
  have hi : ∀ {f : α → ℝ}, AEStronglyMeasurable f m → (∀ᵐ x ∂m, |f x| ≤ M) → Integrable f m := fun hf h =>
    (integrable_const M).mono' hf h
  have h1 := h.mono fun x hx => hx.l
  have h2 := h.mono fun x hx => hx.r
  refine ⟨hb hM h1, hb hM h2, ?_⟩
  rw [← integral_sub (hi hf h1) (hi hf' h2), mul_assoc]
  exact hb (mul_nonneg hM hδ) (h.mono fun x hx => hx.d)

end Cl

end Flow

end ConformalPhi4
