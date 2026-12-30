/-
连通性：一步之后的活动度支在连通的聚合物上；边界修正为零时第三次归并是恒等。
-/
import ConformalPhi4.LocalStep

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Polymer Cluster Extraction Reblock ActBound

open Classical in
section

variable {ι : Type*} {T : ι → ι → Prop}

lemma conn_singleton (r : ι → ι → Prop) (x : ι) : Conn r {x} :=
  ⟨singleton_nonempty x, fun 𝒜 h1 h2 _ => by
    rcases subset_singleton_iff.1 h1 with h3 | h3
    · exact absurd h3 h2.ne_empty
    · exact h3⟩

/-- 连通的对象族，每个支集连通，则并连通。 -/
lemma conn_supp {α : Type*} [DecidableEq α] {s : α → Finset ι} {𝒞 : Finset α}
    (hc : Conn (tch T s) 𝒞) (hs : ∀ a ∈ 𝒞, Conn T (s a)) : Conn T (supp s 𝒞) := by
  obtain ⟨⟨a₀, ha₀⟩, hc⟩ := hc
  refine ⟨?_, fun 𝒜 h1 h2 h3 => ?_⟩
  · obtain ⟨x, hx⟩ := (hs a₀ ha₀).1
    exact ⟨x, mem_biUnion.2 ⟨a₀, ha₀, hx⟩⟩
  have hdich : ∀ a ∈ 𝒞, ∀ x ∈ s a, x ∈ 𝒜 → s a ⊆ 𝒜 := by
    intro a ha x hx hxA
    have h4 := (hs a ha).2 (s a ∩ 𝒜) inter_subset_left ⟨x, mem_inter.2 ⟨hx, hxA⟩⟩
      fun y hy z hz hz' => h3 y (mem_inter.1 hy).2 z (mem_biUnion.2 ⟨a, ha, hz⟩)
        fun h5 => hz' (mem_inter.2 ⟨hz, h5⟩)
    exact inter_eq_left.1 h4
  have h5 := hc (𝒞.filter fun a => s a ⊆ 𝒜) (filter_subset _ _) ?_ ?_
  · refine subset_antisymm h1 fun x hx => ?_
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hx
    rw [← h5] at ha
    exact (mem_filter.1 ha).2 hxa
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 (h1 hx)
    exact ⟨a, mem_filter.2 ⟨ha, hdich a ha x hxa hx⟩⟩
  · intro a ha b hb hb' ht
    obtain ⟨h6, h7⟩ := mem_filter.1 ha
    rcases ht with rfl | ht
    · exact hb' ha
    · refine ht fun x hx y hy hxy => ?_
      have h8 : y ∉ 𝒜 := fun h9 => hb' (mem_filter.2 ⟨hb, hdich b hb y hy h9⟩)
      exact h3 x (h7 hx) y (mem_biUnion.2 ⟨b, hb, hy⟩) h8 hxy

lemma conn_image {q : ι → ι} (hq : ∀ x y, T x y → T (q x) (q y)) {X : Finset ι} (h : Conn T X) :
    Conn T (X.image q) := by
  refine ⟨h.1.image q, fun 𝒜 h1 h2 h3 => ?_⟩
  have h4 := h.2 (X.filter fun x => q x ∈ 𝒜) (filter_subset _ _) ?_ ?_
  · refine subset_antisymm h1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← h4] at hx; exact (mem_filter.1 hx).2
  · obtain ⟨y, hy⟩ := h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (h1 hy)
    exact ⟨x, mem_filter.2 ⟨hx, hy⟩⟩
  · intro x hx y hy hy' ht
    exact h3 _ (mem_filter.1 hx).2 _ (mem_image_of_mem q hy) (fun h5 => hy' (mem_filter.2 ⟨hy, h5⟩))
      (hq x y ht)

/-- 归并活动度的支集。 -/
lemma act_conn {α M : Type*} [DecidableEq α] [CommRing M] {s : α → Finset ι} {S : Finset α}
    {Φ : Finset α → M} (h : ∀ 𝒞 ⊆ S, Φ 𝒞 ≠ 0 → ∀ a ∈ 𝒞, Conn T (s a)) {Z : Finset ι}
    (hZ : ¬ Conn T Z) : act T s S Φ Z = 0 := by
  refine sum_eq_zero fun 𝒞 h𝒞 => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 h𝒞
  obtain ⟨h3, h4⟩ := mem_filter.1 h1
  by_contra h5
  exact hZ (h2 ▸ conn_supp h4 (h 𝒞 (mem_powerset.1 h3) h5))

variable {R : Type*} [CommRing R] {q : ι → ι} {Λ : Finset ι} {Sm : Finset (Finset ι)} {𝔼 : R → ℝ}
  {v : ι → ℝ} {K : Finset ι → R} {P : ι → R} {f fi : Finset ι → ι → ℝ} {v'' cst : ι → ℝ}

lemma 𝒮_conn (hq : ∀ x y, T x y → T (q x) (q y)) (h0 : 𝔼 0 = 0)
    (hK : ∀ X ∈ polys Λ, ¬ Conn T X → K X = 0) {Z : Finset ι} (hZ : ¬ Conn T Z) :
    𝒮 q T T Λ 𝔼 v K P Z = 0 := by
  refine act_conn (fun 𝒞 h𝒞 hne a ha => ?_) hZ
  rcases a with X | i
  · refine conn_image hq ?_
    by_contra hX
    refine hne ?_
    have h1 : X ∈ polys Λ := by simpa using h𝒞 ha
    rw [wgt]; split_ifs
    · rw [prod_eq_zero (mem_toLeft.2 ha) (hK X h1 hX), zero_mul, h0, zero_mul]
    · rfl
  · exact conn_singleton T _

lemma K₂_conn (hq : ∀ x y, T x y → T (q x) (q y)) (h0 : 𝔼 0 = 0)
    (hK : ∀ X ∈ polys Λ, ¬ Conn T X → K X = 0) (hS : ∀ W ∈ Sm, Conn T W) {Z : Finset ι}
    (hZ : ¬ Conn T Z) : K₂ T q Λ Sm 𝔼 v K P f fi Z = 0 := by
  refine act_conn (fun 𝒞 h𝒞 hne a ha => ?_) hZ
  rcases a with Y | W
  · simp only [Sum.elim_inl, id]
    by_contra hY
    refine hne ?_
    have h1 : Jp T f Sm Y = 0 := act_conn (fun 𝒟 h𝒟 _ W hW => hS W (h𝒟 hW)) hY
    rw [term]; split_ifs
    · rw [prod_eq_zero (mem_toLeft.2 ha) (show Kt T _ _ f Sm Y = 0 by
        rw [Kt, 𝒮_conn hq h0 hK hY, h1, mul_zero, sub_zero]), mul_zero, zero_mul]
    · rfl
  · have h1 : W ∈ Sm := by simpa using h𝒞 ha
    exact hS W h1

/-- **一步之后的活动度支在连通的聚合物上。** -/
theorem Knew_conn (hq : ∀ x y, T x y → T (q x) (q y)) (h0 : 𝔼 0 = 0)
    (hK : ∀ X ∈ polys Λ, ¬ Conn T X → K X = 0) (hS : ∀ W ∈ Sm, Conn T W) {Z : Finset ι}
    (hZ : ¬ Conn T Z) : Knew T q Λ Sm 𝔼 v K P f fi v'' cst Z = 0 := by
  rw [Knew]
  rw [𝒮_conn (q := id) (T := T) (fun _ _ h => h) rfl (fun Y _ hY => K₂_conn hq h0 hK hS hY) hZ,
    mul_zero]

/-- **边界修正为零时，第三次归并是恒等**，`Knew` 就是附录 B 的 `ℰ(S, F₀, F₁)`。 -/
theorem Knew_noBdry {Z : Finset ι} (hne : Z.Nonempty) (hZ : Z ⊆ Λ.image q)
    (hP : ∀ l ∈ Z, P₃ q Λ Sm v f v'' cst l = 0) :
    Knew T q Λ Sm 𝔼 v K P f fi v'' cst Z = (∏ l ∈ Z, cst l)⁻¹ * K₂ T q Λ Sm 𝔼 v K P f fi Z := by
  rw [Knew]
  congr 1
  rw [𝒮, act, sum_eq_single_of_mem {Sum.inl Z} ?_ ?_]
  · have h1 : ({Sum.inl Z} : Finset (Finset ι ⊕ ι)).toLeft = {Z} := by ext; simp
    have h2 : ({Sum.inl Z} : Finset (Finset ι ⊕ ι)).toRight = ∅ := by ext; simp
    have h3 : Ok T ({Sum.inl Z} : Finset (Finset ι ⊕ ι)) := by
      refine ⟨?_, by rw [h2]; exact disjoint_empty_left _⟩
      rw [h1]
      intro Y hY Y' hY' h
      exact absurd ((mem_singleton.1 hY).trans (mem_singleton.1 hY').symm) h
    have h4 : units id (Λ.image q) (supp (cl id) {Sum.inl Z}) \ occ {Sum.inl Z} = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      intro x hx
      have h5 := (mem_filter.1 hx).2
      simp only [supp, singleton_biUnion, cl, Sum.elim_inl, image_id, id] at h5
      rw [occ, h1]; exact mem_union_left _ (mem_U.2 ⟨Z, mem_singleton_self _, h5⟩)
    rw [wgt, if_pos h3, h4, h1, h2, prod_singleton, prod_empty, wt, prod_empty, mul_one, mul_one]
    rfl
  · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 ?_), ?_⟩, ?_⟩
    · exact inl_mem_disjSum.2 (mem_polys.2 ⟨hZ, hne⟩)
    · refine ⟨singleton_nonempty _, fun 𝒜 h1 h2 _ => ?_⟩
      rcases subset_singleton_iff.1 h1 with h3 | h3
      · exact absurd h3 h2.ne_empty
      · exact h3
    · simp [supp, cl]
  · intro 𝒞 h𝒞 hne'
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝒞
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    rw [wgt]; split_ifs with hok
    swap
    · rfl
    by_cases hr : 𝒞.toRight = ∅
    swap
    · obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.2 hr
      have h5 : l ∈ Z := by
        rw [← h2]
        exact mem_biUnion.2 ⟨_, mem_toRight.1 hl, by simp [cl]⟩
      rw [prod_eq_zero hl (hP l h5), mul_zero]
      show (0 : ℝ) * _ = 0
      rw [zero_mul]
    · exfalso
      obtain ⟨a, ha⟩ := h4.1
      obtain ⟨Y, rfl⟩ : ∃ Y, a = Sum.inl Y := by
        rcases a with Y | l
        · exact ⟨Y, rfl⟩
        · exact absurd (mem_toRight.2 ha) (by rw [hr]; exact notMem_empty _)
      have h5 : ({Sum.inl Y} : Finset (Finset ι ⊕ ι)) = 𝒞 := by
        refine h4.2 _ (singleton_subset_iff.2 ha) (singleton_nonempty _) ?_
        intro x hx y hy hyx ht
        rw [mem_singleton] at hx hyx
        subst hx
        rcases y with Y' | l
        · have h6 : Y ≠ Y' := fun h => hyx (by rw [h])
          have h7 := hok.1 Y (mem_toLeft.2 ha) Y' (mem_toLeft.2 hy) h6
          rcases ht with ht | ht
          · exact hyx ht.symm
          · exact ht (by simpa [cl] using h7)
        · exact absurd (mem_toRight.2 hy) (by rw [hr]; exact notMem_empty _)
      rw [← h5] at h2 hne'
      simp only [supp, singleton_biUnion, cl, Sum.elim_inl, image_id] at h2
      exact hne' (by rw [h2])

end

end Step

end ConformalPhi4
