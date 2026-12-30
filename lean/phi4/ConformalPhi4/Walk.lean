/-
几何（引理 9.1(a) 用到的那一半）：取 `L`-闭包时块数的减少。

  * `exists_walk`：连通的有限集有一条经过每个点、长度不超过 `2|X| - 1` 的行走；
  * `card_image_le`：若每 `m` 步以内的行走在商映射 `q` 下至多有 `N` 个像，则 `|q(X)| ≤ N (2|X| / m + 1)`；
  * 格 `ℤ³` 上，`q` 为除以 `L` 取整时，`N = 8`，`m = L`，于是 `|X| ≥ 9`、`L ≥ 180` 时
    `|q(X)| ≤ (8/9) |X|`。

不用生成树。
-/
import ConformalPhi4.Cluster
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Push

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Walk

open Cluster

open Classical in
section

variable {ι κ : Type*} {T : ι → ι → Prop}

/-- 连通集有短的闭行走（以列表表示，相邻两项接触）。 -/
theorem exists_walk (hsymm : ∀ x y, T x y → T y x) {X : Finset ι} (hX : Conn T X) :
    ∃ l : List ι, l.IsChain T ∧ (∀ x, x ∈ l ↔ x ∈ X) ∧ l.length + 1 ≤ 2 * X.card := by
  -- 取被短行走覆盖的最大子集
  set P : Finset ι → Prop := fun A => A ⊆ X ∧ A.Nonempty ∧
    ∃ l : List ι, l.IsChain T ∧ (∀ x, x ∈ l ↔ x ∈ A) ∧ l.length + 1 ≤ 2 * A.card with hP
  obtain ⟨a, ha⟩ := hX.1
  have h0 : ((X.powerset.filter P)).Nonempty := by
    refine ⟨{a}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 ha),
      singleton_subset_iff.2 ha, singleton_nonempty _, [a], ?_, ?_, ?_⟩⟩
    · exact List.isChain_singleton _
    · intro x; simp
    · simp
  obtain ⟨A, hA, hmax⟩ := exists_max_image _ Finset.card h0
  obtain ⟨-, hAX, hAne, l, hl1, hl2, hl3⟩ := mem_filter.1 hA
  by_cases hcl : Closed T X A
  · have := hX.2 A hAX hAne hcl
    subst this
    exact ⟨l, hl1, hl2, hl3⟩
  · exfalso
    simp only [Closed] at hcl
    push Not at hcl
    obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hcl
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((hl2 x).2 hx)
    have hcard : (insert y A).card = A.card + 1 := card_insert_of_notMem hyA
    have h1 : insert y A ∈ X.powerset.filter P := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hy hAX), insert_subset hy hAX,
        ⟨y, mem_insert_self _ _⟩, u ++ x :: y :: x :: v, ?_, ?_, ?_⟩
      · rw [List.isChain_append] at hl1 ⊢
        obtain ⟨h2, h3, h4⟩ := hl1
        refine ⟨h2, ?_, by simpa using h4⟩
        exact List.IsChain.cons_cons hxy (List.IsChain.cons_cons (hsymm _ _ hxy) h3)
      · intro z
        have := hl2 z
        simp only [List.mem_append, List.mem_cons, mem_insert] at this ⊢
        rw [← this]; tauto
      · rw [hcard]
        simp only [List.length_append, List.length_cons] at hl3 ⊢
        omega
    have h2 := hmax _ h1
    omega

/-- 行走的像：每段长 `m` 的行走至多有 `N` 个像，则总数不超过 `N (⌊len/m⌋ + 1)`。 -/
theorem card_toFinset_map_le (q : ι → κ) {m N : ℕ} (hm : 0 < m)
    (h : ∀ l : List ι, l.IsChain T → l.length ≤ m → (l.map q).toFinset.card ≤ N) :
    ∀ l : List ι, l.IsChain T → (l.map q).toFinset.card ≤ N * (l.length / m + 1) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    intro hl
    by_cases hlm : l.length ≤ m
    · exact (h l hl hlm).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    · push Not at hlm
      have h1 : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
      have h2 := hl
      rw [h1, List.isChain_append] at h2
      have h3 := h (l.take m) h2.1 (by rw [List.length_take]; exact min_le_left _ _)
      have h4 := ih (l.drop m).length (by rw [List.length_drop]; omega) (l.drop m) rfl h2.2.1
      have h5 : (l.map q).toFinset = ((l.take m).map q).toFinset ∪ ((l.drop m).map q).toFinset := by
        rw [← List.toFinset_append, ← List.map_append, List.take_append_drop]
      rw [h5]
      refine (card_union_le _ _).trans ((Nat.add_le_add h3 h4).trans ?_)
      rw [List.length_drop]
      have h6 : l.length / m = (l.length - m) / m + 1 := by
        rw [Nat.div_eq_sub_div hm hlm.le]
      rw [h6]; ring_nf; exact le_rfl

theorem card_image_le (hsymm : ∀ x y, T x y → T y x) (q : ι → κ) {m N : ℕ} (hm : 0 < m)
    (h : ∀ l : List ι, l.IsChain T → l.length ≤ m → (l.map q).toFinset.card ≤ N)
    {X : Finset ι} (hX : Conn T X) : (X.image q).card ≤ N * ((2 * X.card - 1) / m + 1) := by
  obtain ⟨l, h1, h2, h3⟩ := exists_walk hsymm hX
  have h4 : X.image q = (l.map q).toFinset := by
    ext y; simp only [mem_image, List.mem_toFinset, List.mem_map, h2]
  rw [h4]
  refine (card_toFinset_map_le q hm h l h1).trans (Nat.mul_le_mul_left _ ?_)
  exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

end

end Walk

end ConformalPhi4
