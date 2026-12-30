/-
逐变量的 Schwarz 引理，用来代替抽取因子与团展开的 Cauchy 估计。

`H` 是复变量 `z_a`（`a ∈ A`）的函数，在多圆盘 `|z_a| ≤ R` 中逐变量解析，`|H| ≤ B`，则
`|∑_{S ⊆ A} (-1)^{|A ∖ S|} H(1_S)| ≤ B (2/R)^{|A|}`。
-/
import Mathlib.Analysis.Complex.Schwarz

open Finset Metric

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace IterDiff

/-- 一个变量。 -/
lemma one_var {g : ℂ → ℂ} {R B : ℝ} (hR : 1 < R) (hd : DifferentiableOn ℂ g (ball 0 R))
    (hb : ∀ w, ‖w‖ ≤ R → ‖g w‖ ≤ B) : ‖g 1 - g 0‖ ≤ B * (2 / R) := by
  have hR0 : 0 < R := by linarith
  have h0 := hb 0 (by simpa using hR0.le)
  have hm : Set.MapsTo g (ball 0 R) (closedBall (g 0) (2 * B)) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall, dist_eq_norm]
    have h1 := norm_sub_le (g w) (g 0)
    have h2 := hb w hw.le
    linarith
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (z := 1) (by rw [mem_ball_zero_iff, norm_one]; exact hR)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h1
  exact h1.trans (le_of_eq (by ring))

variable {α : Type*} [DecidableEq α]

/-- `S` 的示性函数。 -/
def ind (S : Finset α) (a : α) : ℂ := if a ∈ S then 1 else 0

/-- 交错和。 -/
noncomputable def alt (A : Finset α) (H : (α → ℂ) → ℂ) : ℂ :=
  ∑ S ∈ A.powerset, (-1) ^ (A \ S).card * H (ind S)

/-- 逐变量解析且有界。 -/
structure AnB (H : (α → ℂ) → ℂ) (R B : ℝ) : Prop where
  diff : ∀ z : α → ℂ, (∀ b, ‖z b‖ ≤ R) → ∀ a,
    DifferentiableOn ℂ (fun w => H (Function.update z a w)) (ball 0 R)
  bd : ∀ z : α → ℂ, (∀ b, ‖z b‖ ≤ R) → ‖H z‖ ≤ B

lemma upd_le {R : ℝ} {z : α → ℂ} (hz : ∀ b, ‖z b‖ ≤ R) {a : α} {w : ℂ} (hw : ‖w‖ ≤ R) :
    ∀ b, ‖Function.update z a w b‖ ≤ R := fun b => by
  by_cases hb : b = a
  · subst hb; rwa [Function.update_self]
  · rw [Function.update_of_ne hb]; exact hz b

/-- 对一个变量取差。 -/
lemma AnB.step {H : (α → ℂ) → ℂ} {R B : ℝ} (h : AnB H R B) (hR : 1 < R) (a : α) :
    AnB (fun z => H (Function.update z a 1) - H (Function.update z a 0)) R (B * (2 / R)) where
  diff := by
    intro z hz b
    have h1 : ∀ c : ℂ, ‖c‖ ≤ R → DifferentiableOn ℂ
        (fun w => H (Function.update (Function.update z b w) a c)) (ball 0 R) := by
      intro c hc
      by_cases hb : b = a
      · subst hb
        simp only [Function.update_idem]
        exact differentiableOn_const _
      · simp only [Function.update_comm hb]
        exact h.diff _ (upd_le hz hc) b
    exact (h1 1 (by rw [norm_one]; exact hR.le)).sub (h1 0 (by rw [norm_zero]; linarith))
  bd := fun z hz => one_var (g := fun w => H (Function.update z a w)) hR (h.diff z hz a)
    fun w hw => h.bd _ (upd_le hz hw)

lemma alt_insert {A : Finset α} {a : α} (ha : a ∉ A) (H : (α → ℂ) → ℂ) :
    alt (insert a A) H = alt A fun z => H (Function.update z a 1) - H (Function.update z a 0) := by
  have h1 : Disjoint A.powerset (A.powerset.image (insert a)) := by
    refine disjoint_left.2 fun S hS hS' => ?_
    obtain ⟨S', _, rfl⟩ := mem_image.1 hS'
    exact ha (mem_powerset.1 hS (mem_insert_self _ _))
  have h2 : Set.InjOn (insert a) (A.powerset : Set (Finset α)) := by
    intro S hS S' hS' he
    have h3 : a ∉ S := fun h => ha (mem_powerset.1 hS h)
    have h4 : a ∉ S' := fun h => ha (mem_powerset.1 hS' h)
    rw [← erase_insert h3, ← erase_insert h4]
    exact congrArg (fun T => T.erase a) he
  rw [alt, alt, powerset_insert, sum_union h1, sum_image h2, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h3 : a ∉ S := fun h => ha (mem_powerset.1 hS h)
  have h4 : (insert a A \ S).card = (A \ S).card + 1 := by
    rw [insert_sdiff_of_notMem _ h3, card_insert_of_notMem fun h => ha (mem_sdiff.1 h).1]
  have h5 : insert a A \ insert a S = A \ S := by
    ext x; simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h6 | h6, h7⟩
      · exact absurd (Or.inl h6) h7
      · exact ⟨h6, fun h8 => h7 (Or.inr h8)⟩
    · rintro ⟨h6, h7⟩
      exact ⟨Or.inr h6, fun h8 => h8.elim (fun h9 => ha (h9 ▸ h6)) h7⟩
  have h6 : Function.update (ind S) a 1 = ind (insert a S) := by
    funext b
    by_cases hb : b = a
    · subst hb; simp [ind]
    · rw [Function.update_of_ne hb]; simp [ind, hb]
  have h7 : Function.update (ind S) a 0 = ind S := by
    funext b
    by_cases hb : b = a
    · subst hb; simp [ind, h3]
    · rw [Function.update_of_ne hb]
  rw [h4, h5, h6, h7, pow_succ]; ring

/-- **逐变量 Schwarz 引理。** -/
theorem norm_alt_le {R : ℝ} (hR : 1 < R) (A : Finset α) :
    ∀ {H : (α → ℂ) → ℂ} {B : ℝ}, AnB H R B → ‖alt A H‖ ≤ B * (2 / R) ^ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro H B h
    have h1 := h.bd (ind ∅) fun b => by simp only [ind, notMem_empty, if_false, norm_zero]; linarith
    simpa [alt] using h1
  | insert a A ha ih =>
    intro H B h
    rw [alt_insert ha, card_insert_of_notMem ha]
    refine (ih (h.step hR a)).trans (le_of_eq ?_)
    rw [pow_succ]; ring

end IterDiff

end ConformalPhi4
