/-
(15.12)：不含于 `U` 的连通聚合物，把 `U` 中的部分取 `L`-闭包、把相邻的一圈冻结之后，权的指数下降的量
不少于活跃块数的 `1/217`。

`X` 分成三部分：`U` 中的（要并成 `L`-块），`E` 中的（刚冻结，权由 `M₁²` 降为 `M₁`），其余的（早已冻结，
与 `U` 不接触）。`U` 中每个连通分支都接触 `E` 的一个块，所以分支数 `≤ 27 |X ∩ E|`。
-/
import ConformalPhi4.Cluster
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Cluster

open Classical in
/-- **权的增益**。`drop = |X ∩ E| + 2 (|X ∩ U| - |q(X ∩ U)|)`，结论是 `|X ∩ U| + |X ∩ E| ≤ 217 drop`，
写成不含减法的形式。 -/
theorem gain {ι : Type*} {T : ι → ι → Prop} {q : ι → ι} (hs : ∀ x y, T x y → T y x)
    {U E X : Finset ι} (hX : Conn T X) (hXU : ¬ X ⊆ U)
    (hE : ∀ x ∈ X, x ∉ U → x ∉ E → ∀ y ∈ X, y ∈ U → ¬ T y x)
    (hdeg : ∀ e ∈ E, (U.filter (T e)).card ≤ 27)
    (hclos : ∀ C ⊆ U, Conn T C → 9 ≤ C.card → 9 * (C.image q).card ≤ 8 * C.card) :
    (X ∩ U).card + (X ∩ E).card + 434 * ((X ∩ U).image q).card ≤
      217 * (X ∩ E).card + 434 * (X ∩ U).card := by
  set A := X ∩ U with hA
  set 𝒦 := A.image (comp T A) with h𝒦
  -- 分支划分 `A`
  have hmem : ∀ a ∈ A, a ∈ comp T A a := fun a ha => mem_comp_self ha
  have hcomp : ∀ C ∈ 𝒦, ∀ a ∈ C, a ∈ A ∧ comp T A a = C := by
    intro C hC a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hC
    have haA := comp_subset _ _ ha
    refine ⟨haA, ?_⟩
    by_contra hne
    have hdisj : Disjoint (comp T A a) (comp T A b) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      -- 两个含公共点的分支相同
      have key : ∀ c d, c ∈ A → x ∈ comp T A c → x ∈ comp T A d → comp T A c ⊆ comp T A d := by
        intro c d hc h1 h2
        have h3 : comp T A c ∩ comp T A d = comp T A c := by
          refine (conn_comp hs hc).2 _ inter_subset_left ⟨x, mem_inter.2 ⟨h1, h2⟩⟩ ?_
          intro u hu v hv hvn huv
          refine hvn (mem_inter.2 ⟨hv, ?_⟩)
          by_contra h
          exact closed_comp A d u (mem_inter.1 hu).2 v (comp_subset _ _ hv) h huv
        exact h3 ▸ inter_subset_right
      exact hne ((key a b haA hx hx').antisymm (key b a hb hx' hx))
    exact disjoint_left.1 hdisj (hmem a haA) ha
  have hcard : A.card = ∑ C ∈ 𝒦, C.card := by
    rw [card_eq_sum_card_fiberwise (f := comp T A) (t := 𝒦) fun a ha => mem_image_of_mem _ ha]
    refine sum_congr rfl fun C hC => congrArg card ?_
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨ha, rfl⟩; exact hmem a ha
    · exact fun ha => hcomp C hC a ha
  have himg : (A.image q).card ≤ ∑ C ∈ 𝒦, (C.image q).card := by
    have : A.image q ⊆ 𝒦.biUnion fun C => C.image q := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      exact mem_biUnion.2 ⟨comp T A a, mem_image_of_mem _ ha, mem_image_of_mem _ (hmem a ha)⟩
    exact (card_le_card this).trans card_biUnion_le
  -- 每个分支的估计
  have hone : ∀ C ∈ 𝒦, C.card + 9 * (C.image q).card ≤ 8 + 9 * C.card := by
    intro C hC
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hC
    have h1 : ((comp T A b).image q).card ≤ (comp T A b).card := card_image_le
    by_cases h9 : 9 ≤ (comp T A b).card
    · have := hclos (comp T A b) ((comp_subset _ _).trans inter_subset_right) (conn_comp hs hb) h9
      omega
    · omega
  -- 分支数
  have hnum : 𝒦.card ≤ 27 * (X ∩ E).card := by
    have htouch : ∀ C ∈ 𝒦, ∃ e ∈ X ∩ E, ∃ c ∈ C, T e c := by
      intro C hC
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hC
      by_contra hno
      push Not at hno
      have hcl : Closed T X (comp T A b) := by
        intro x hx y hy hyn hxy
        by_cases hyU : y ∈ U
        · exact closed_comp A b x hx y (mem_inter.2 ⟨hy, hyU⟩) hyn hxy
        · by_cases hyE : y ∈ E
          · exact hno y (mem_inter.2 ⟨hy, hyE⟩) x hx (hs _ _ hxy)
          · have hx' := mem_inter.1 (comp_subset _ _ hx)
            exact hE y hy hyU hyE x hx'.1 hx'.2 hxy
      have := hX.2 _ ((comp_subset _ _).trans inter_subset_left) ⟨b, hmem b hb⟩ hcl
      exact hXU (this ▸ (comp_subset _ _).trans inter_subset_right)
    have hsub : 𝒦 ⊆ (X ∩ E).biUnion fun e => ((U.filter (T e)).filter (· ∈ A)).image (comp T A) := by
      intro C hC
      obtain ⟨e, he, c, hc, ht⟩ := htouch C hC
      obtain ⟨hcA, hcC⟩ := hcomp C hC c hc
      exact mem_biUnion.2 ⟨e, he, mem_image.2 ⟨c, mem_filter.2 ⟨mem_filter.2
        ⟨(mem_inter.1 hcA).2, ht⟩, hcA⟩, hcC⟩⟩
    calc 𝒦.card ≤ ∑ e ∈ X ∩ E, (((U.filter (T e)).filter (· ∈ A)).image (comp T A)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _e ∈ X ∩ E, 27 := sum_le_sum fun e he =>
          card_image_le.trans ((card_le_card (filter_subset _ _)).trans (hdeg e (mem_inter.1 he).2))
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hsum : A.card + 9 * ∑ C ∈ 𝒦, (C.image q).card ≤ 8 * 𝒦.card + 9 * A.card := by
    have := sum_le_sum hone
    simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, ← hcard] at this
    omega
  have h1 : (A.image q).card ≤ A.card := card_image_le
  omega

end Step

end ConformalPhi4
