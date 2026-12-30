/-
涨落积分与重新分块（[2] (4.7)–(4.12)，文稿引理 9.2 的第一步），有限区域 `Λ`，纯代数。

`ι` 是单位块，`κ` 是 `L`-块，`q : ι → κ` 是所属关系。`R` 是涨落场与粗场的泛函环，`R'` 是粗场的泛函环，
`𝔼 : R → R'` 是对涨落场的积分，`Int` 是可积性（`𝔼` 只对可积的元素可加）。唯一的概率输入是有限程
独立性 `indep`：支在不接触的 `L`-块集上的泛函，积分因子化。`q` 可以是任意映射，所以可变尺度的铺砌
（一部分块并成 `L`-块，其余的块不变）也包括在内。结论：

  `𝔼 𝒵[ṽ + P, K] = 𝒵'[ṽ_L, 𝒮]`，`𝒮` 由连通团给出。
-/
import ConformalPhi4.Extraction
import Mathlib.Algebra.Ring.Subring.Basic

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reblock

open Polymer Cluster Extraction

open Classical in
section

variable {ι κ R R' : Type*} [CommRing R] [CommRing R']

/-- 涨落积分的抽象：`c` 是常数（只依赖粗场的泛函）的嵌入，`Loc Z` 是只依赖 `Z` 上的场的泛函。 -/
structure Fluct (T' : κ → κ → Prop) (c : R' →+* R) (𝔼 : R → R') (Int : R → Prop)
    (Loc : Finset κ → Subring R) : Prop where
  const : ∀ a b, 𝔼 (c a * b) = a * 𝔼 b
  one : 𝔼 1 = 1
  int_zero : Int 0
  int_add : ∀ {a b}, Int a → Int b → Int (a + b)
  int_const : ∀ a {b}, Int b → Int (c a * b)
  add : ∀ {a b}, Int a → Int b → 𝔼 (a + b) = 𝔼 a + 𝔼 b
  mono : ∀ {Z Z'}, Z ⊆ Z' → Loc Z ≤ Loc Z'
  /-- 有限程：`Γ` 的程不超过 `L`，所以不接触的 `L`-块集上的涨落场独立。 -/
  indep : ∀ {Z Z'}, Apart T' Z Z' → ∀ a ∈ Loc Z, ∀ b ∈ Loc Z', 𝔼 (a * b) = 𝔼 a * 𝔼 b

lemma Fluct.int_sum {T' : κ → κ → Prop} {c : R' →+* R} {𝔼 : R → R'} {Int : R → Prop}
    {Loc : Finset κ → Subring R} (h : Fluct T' c 𝔼 Int Loc) {β : Type*} (s : Finset β) (f : β → R)
    (hf : ∀ i ∈ s, Int (f i)) : Int (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact h.int_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact h.int_add (hf a (mem_insert_self _ _)) (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma Fluct.sum {T' : κ → κ → Prop} {c : R' →+* R} {𝔼 : R → R'} {Int : R → Prop}
    {Loc : Finset κ → Subring R} (h : Fluct T' c 𝔼 Int Loc) {β : Type*} (s : Finset β) (f : β → R)
    (hf : ∀ i ∈ s, Int (f i)) : 𝔼 (∑ i ∈ s, f i) = ∑ i ∈ s, 𝔼 (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := h.const 0 0
    rw [sum_empty, sum_empty]
    simpa using this
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, h.add (hf a (mem_insert_self _ _)) (h.int_sum s f fun i hi =>
      hf i (mem_insert_of_mem hi)), ih fun i hi => hf i (mem_insert_of_mem hi)]

variable (q : ι → κ) (T : ι → ι → Prop)

/-- 对象（聚合物 `X` 带 `K(X)`，或单位块 `Δ` 带 `P(Δ)`）的 `L`-闭包。 -/
noncomputable def cl : Finset ι ⊕ ι → Finset κ :=
  Sum.elim (fun X => X.image q) (fun i => {q i})

/-- 对象族占据的单位块。 -/
noncomputable def occ (𝒞 : Finset (Finset ι ⊕ ι)) : Finset ι := U 𝒞.toLeft ∪ 𝒞.toRight

/-- 相容：聚合物互不接触，`P` 块不在聚合物中。 -/
def Ok (𝒞 : Finset (Finset ι ⊕ ι)) : Prop :=
  PW (Apart T) id 𝒞.toLeft ∧ Disjoint 𝒞.toRight (U 𝒞.toLeft)

/-- `L`-块集 `Z` 中的单位块。 -/
noncomputable def units (Λ : Finset ι) (Z : Finset κ) : Finset ι := Λ.filter fun i => q i ∈ Z

/-- 一个对象族的积分权：`𝔼[∏ K ∏ P] ∏_{Δ ⊂ Z, 未占据} ṽ(Δ)`。 -/
noncomputable def wgt (Λ : Finset ι) (𝔼 : R → R') (v : ι → R') (K : Finset ι → R) (P : ι → R)
    (𝒞 : Finset (Finset ι ⊕ ι)) : R' :=
  if Ok T 𝒞 then 𝔼 ((∏ X ∈ 𝒞.toLeft, K X) * ∏ i ∈ 𝒞.toRight, P i) *
    wt v (units q Λ (supp (cl q) 𝒞) \ occ 𝒞) else 0

/-- **`𝒮 = S(K)^♮`**，[2] (4.11)：`L`-闭包连通且并为 `Z` 的团之和。 -/
noncomputable def 𝒮 (T' : κ → κ → Prop) (Λ : Finset ι) (𝔼 : R → R') (v : ι → R') (K : Finset ι → R) (P : ι → R)
    (Z : Finset κ) : R' :=
  act T' (cl q) ((polys Λ).disjSum Λ) (wgt q T Λ 𝔼 v K P) Z

variable {q T}

lemma mem_supp_cl {𝒞 : Finset (Finset ι ⊕ ι)} {i : ι} (hi : i ∈ occ 𝒞) : q i ∈ supp (cl q) 𝒞 := by
  rcases mem_union.1 hi with h | h
  · obtain ⟨X, hX, hiX⟩ := mem_U.1 h
    exact mem_biUnion.2 ⟨_, mem_toLeft.1 hX, mem_image_of_mem q hiX⟩
  · exact mem_biUnion.2 ⟨_, mem_toRight.1 h, mem_singleton_self _⟩

lemma supp_union {α : Type*} [DecidableEq α] (s : α → Finset κ) (𝒜 ℬ : Finset α) :
    supp s (𝒜 ∪ ℬ) = supp s 𝒜 ∪ supp s ℬ := by
  ext x
  simp only [supp, mem_biUnion, mem_union]
  constructor
  · rintro ⟨a, h | h, hx⟩
    · exact Or.inl ⟨a, h, hx⟩
    · exact Or.inr ⟨a, h, hx⟩
  · rintro (⟨a, h, hx⟩ | ⟨a, h, hx⟩)
    · exact ⟨a, Or.inl h, hx⟩
    · exact ⟨a, Or.inr h, hx⟩

lemma units_union (Λ : Finset ι) {T' : κ → κ → Prop} (hrefl' : ∀ x, T' x x) {𝒜 ℬ : Finset (Finset ι ⊕ ι)}
    (hZ : Apart T' (supp (cl q) 𝒜) (supp (cl q) ℬ)) :
    units q Λ (supp (cl q) (𝒜 ∪ ℬ)) \ occ (𝒜 ∪ ℬ) =
      (units q Λ (supp (cl q) 𝒜) \ occ 𝒜) ∪ (units q Λ (supp (cl q) ℬ) \ occ ℬ) := by
  ext i
  have h1 : q i ∈ supp (cl q) 𝒜 → i ∉ occ ℬ := fun h h' =>
    hZ _ h _ (mem_supp_cl h') (hrefl' _)
  have h2 : q i ∈ supp (cl q) ℬ → i ∉ occ 𝒜 := fun h h' =>
    hZ _ (mem_supp_cl h') _ h (hrefl' _)
  have h3 : i ∈ occ (𝒜 ∪ ℬ) ↔ i ∈ occ 𝒜 ∨ i ∈ occ ℬ := by
    rw [occ, occ, occ, toLeft_union, toRight_union, U_union]
    simp only [mem_union]; tauto
  have h4 : i ∈ units q Λ (supp (cl q) (𝒜 ∪ ℬ)) ↔
      i ∈ Λ ∧ (q i ∈ supp (cl q) 𝒜 ∨ q i ∈ supp (cl q) ℬ) := by
    rw [supp_union]; simp only [units, mem_filter, mem_union]
  have h5 : ∀ 𝒞, i ∈ units q Λ (supp (cl q) 𝒞) ↔ i ∈ Λ ∧ q i ∈ supp (cl q) 𝒞 := fun 𝒞 => by
    simp only [units, mem_filter]
  rw [mem_sdiff, mem_union, mem_sdiff, mem_sdiff, h3, h4, h5, h5]
  generalize (q i ∈ supp (cl q) 𝒜) = p1 at *
  generalize (q i ∈ supp (cl q) ℬ) = p2 at *
  generalize (i ∈ occ 𝒜) = p3 at *
  generalize (i ∈ occ ℬ) = p4 at *
  tauto

set_option maxHeartbeats 800000 in
lemma wgt_union {T' : κ → κ → Prop} (hrefl' : ∀ x, T' x x) (hsymm : ∀ x y, T x y → T y x)
    (hsymm' : ∀ x y, T' x y → T' y x) (hq : ∀ x y, T x y → T' (q x) (q y)) {c : R' →+* R}
    {𝔼 : R → R'} {Int : R → Prop} {Loc : Finset κ → Subring R} (hE : Fluct T' c 𝔼 Int Loc)
    (v : ι → R') {K : Finset ι → R} {P : ι → R} (hK : ∀ X, K X ∈ Loc (X.image q))
    (hP : ∀ i, P i ∈ Loc {q i}) (Λ : Finset ι)
    (𝒜 ℬ : Finset (Finset ι ⊕ ι)) (h : Far (tch T' (cl q)) 𝒜 ℬ) :
    wgt q T Λ 𝔼 v K P (𝒜 ∪ ℬ) = wgt q T Λ 𝔼 v K P 𝒜 * wgt q T Λ 𝔼 v K P ℬ := by
  obtain ⟨hd, ha⟩ := far_iff.1 h
  have hZ : Apart T' (supp (cl q) 𝒜) (supp (cl q) ℬ) := apart_supp.2 fun a ha' =>
    apart_symm hsymm' (apart_supp.2 fun b hb => apart_symm hsymm' (ha a ha' b hb))
  -- 占据的单位块互不接触
  have hocc : ∀ i ∈ occ 𝒜, ∀ j ∈ occ ℬ, ¬ T i j := fun i hi j hj ht =>
    hZ _ (mem_supp_cl hi) _ (mem_supp_cl hj) (hq i j ht)
  have hoccne : ∀ i ∈ occ 𝒜, i ∉ occ ℬ := fun i hi hj =>
    hZ _ (mem_supp_cl (q := q) hi) _ (mem_supp_cl hj) (hrefl' _)
  have hdL : Disjoint 𝒜.toLeft ℬ.toLeft := disjoint_left.2 fun Y h1 h2 =>
    disjoint_left.1 hd (mem_toLeft.1 h1) (mem_toLeft.1 h2)
  have hdR : Disjoint 𝒜.toRight ℬ.toRight := disjoint_left.2 fun Y h1 h2 =>
    disjoint_left.1 hd (mem_toRight.1 h1) (mem_toRight.1 h2)
  have hsubL : ∀ {𝒞 : Finset (Finset ι ⊕ ι)} {X : Finset ι}, X ∈ 𝒞.toLeft → X ⊆ occ 𝒞 :=
    fun hX i hi => mem_union_left _ (mem_U.2 ⟨_, hX, hi⟩)
  have hOk : Ok T (𝒜 ∪ ℬ) ↔ Ok T 𝒜 ∧ Ok T ℬ := by
    simp only [Ok, toLeft_union, toRight_union, U_union, disjoint_union_left, disjoint_union_right]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun Y hY Y' hY' => h1 Y (mem_union_left _ hY) Y' (mem_union_left _ hY'), h2.1⟩,
        ⟨fun Y hY Y' hY' => h1 Y (mem_union_right _ hY) Y' (mem_union_right _ hY'), h3.2⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun Y hY Y' hY' hne => ?_, ⟨h2, ?_⟩, ?_, h4⟩
      · rcases mem_union.1 hY with h5 | h5 <;> rcases mem_union.1 hY' with h6 | h6
        · exact h1 Y h5 Y' h6 hne
        · exact fun x hx y hy => hocc x (hsubL h5 hx) y (hsubL h6 hy)
        · exact fun x hx y hy ht => hocc y (hsubL h6 hy) x (hsubL h5 hx) (hsymm _ _ ht)
        · exact h3 Y h5 Y' h6 hne
      · exact disjoint_left.2 fun i hi hi' =>
          hoccne i (mem_union_left _ hi') (mem_union_right _ hi)
      · exact disjoint_left.2 fun i hi hi' =>
          hoccne i (mem_union_right _ hi) (mem_union_left _ hi')
  by_cases hA : Ok T 𝒜
  swap
  · rw [wgt, wgt, if_neg hA, if_neg fun h => hA (hOk.1 h).1, zero_mul]
  by_cases hB : Ok T ℬ
  swap
  · rw [wgt, wgt, wgt, if_neg hB, if_neg fun h => hB (hOk.1 h).2, mul_zero]
  rw [wgt, wgt, wgt, if_pos hA, if_pos hB, if_pos (hOk.2 ⟨hA, hB⟩)]
  have hLoc : ∀ 𝒞 : Finset (Finset ι ⊕ ι),
      (∏ X ∈ 𝒞.toLeft, K X) * ∏ i ∈ 𝒞.toRight, P i ∈ Loc (supp (cl q) 𝒞) := by
    intro 𝒞
    refine Subring.mul_mem _ (Subring.prod_mem _ fun X hX => ?_) (Subring.prod_mem _ fun i hi => ?_)
    · exact hE.mono (subset_biUnion_of_mem (cl q) (mem_toLeft.1 hX)) (hK X)
    · exact hE.mono (subset_biUnion_of_mem (cl q) (mem_toRight.1 hi)) (hP i)
  have hprod : (∏ X ∈ (𝒜 ∪ ℬ).toLeft, K X) * ∏ i ∈ (𝒜 ∪ ℬ).toRight, P i =
      ((∏ X ∈ 𝒜.toLeft, K X) * ∏ i ∈ 𝒜.toRight, P i) *
        ((∏ X ∈ ℬ.toLeft, K X) * ∏ i ∈ ℬ.toRight, P i) := by
    rw [toLeft_union, toRight_union, prod_union hdL, prod_union hdR]; ring
  have hunits := units_union (q := q) Λ hrefl' hZ
  have hdu : Disjoint (units q Λ (supp (cl q) 𝒜) \ occ 𝒜) (units q Λ (supp (cl q) ℬ) \ occ ℬ) := by
    refine disjoint_left.2 fun i hi hi' => ?_
    simp only [units, mem_sdiff, mem_filter] at hi hi'
    exact hZ _ hi.1.2 _ hi'.1.2 (hrefl' _)
  rw [hprod, hE.indep hZ _ (hLoc 𝒜) _ (hLoc ℬ), hunits, wt_union v hdu]
  ring

/-- **重新分块**：`𝔼 𝒵[ṽ + P, K] = 𝒵'[ṽ_L, 𝒮]`，`ṽ_L(l) = ∏_{Δ ⊂ l} ṽ(Δ)`。 -/
theorem reblock {T' : κ → κ → Prop} (hrefl' : ∀ x, T' x x) (hsymm : ∀ x y, T x y → T y x)
    (hsymm' : ∀ x y, T' x y → T' y x) (hq : ∀ x y, T x y → T' (q x) (q y)) {c : R' →+* R}
    {𝔼 : R → R'} {Int : R → Prop} {Loc : Finset κ → Subring R} (hE : Fluct T' c 𝔼 Int Loc)
    (v : ι → R') {K : Finset ι → R} {P : ι → R} (hK : ∀ X, K X ∈ Loc (X.image q))
    (hP : ∀ i, P i ∈ Loc {q i}) (Λ : Finset ι)
    (hInt : ∀ 𝒴 ∈ fams T Λ, ∀ 𝒟 ⊆ Λ \ U 𝒴, Int ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i)) :
    𝔼 (gasOn T Λ (fun i => c (v i) + P i) K) =
      gasOn T' (Λ.image q) (fun l => wt v (Λ.filter fun i => q i = l)) (𝒮 q T T' Λ 𝔼 v K P) := by
  set S₂ : Finset (Finset ι ⊕ ι) := (polys Λ).disjSum Λ with hS₂
  have hne : ∀ a ∈ S₂, (cl q a).Nonempty := by
    intro a ha
    rcases mem_disjSum.1 ha with ⟨Y, hY, rfl⟩ | ⟨i, _, rfl⟩
    · exact (mem_polys.1 hY).2.image q
    · exact singleton_nonempty _
  have hsΛ : ∀ a ∈ S₂, cl q a ⊆ Λ.image q := by
    intro a ha
    rcases mem_disjSum.1 ha with ⟨Y, hY, rfl⟩ | ⟨i, hi, rfl⟩
    · exact image_subset_image (mem_polys.1 hY).1
    · exact singleton_subset_iff.2 (mem_image_of_mem q hi)
  have hsupp : ∀ 𝒞 ⊆ S₂, occ 𝒞 ⊆ Λ := by
    intro 𝒞 h𝒞 i hi
    rcases mem_union.1 hi with h | h
    · obtain ⟨X, hX, hiX⟩ := mem_U.1 h
      rcases mem_disjSum.1 (h𝒞 (mem_toLeft.1 hX)) with ⟨Y, hY, he⟩ | ⟨j, _, he⟩
      · exact (mem_polys.1 hY).1 (Sum.inl.inj he ▸ hiX)
      · exact absurd he (by simp)
    · rcases mem_disjSum.1 (h𝒞 (mem_toRight.1 h)) with ⟨Y, _, he⟩ | ⟨j, hj, he⟩
      · exact absurd he (by simp)
      · exact Sum.inr.inj he ▸ hj
  have h0 : wgt q T Λ 𝔼 v K P ∅ = 1 := by
    have hl : (∅ : Finset (Finset ι ⊕ ι)).toLeft = ∅ := by ext; simp
    have hr : (∅ : Finset (Finset ι ⊕ ι)).toRight = ∅ := by ext; simp
    have hok : Ok T (∅ : Finset (Finset ι ⊕ ι)) := by
      refine ⟨fun Y hY => ?_, ?_⟩
      · rw [hl] at hY; exact absurd hY (notMem_empty _)
      · rw [hr]; exact disjoint_empty_left _
    rw [wgt, if_pos hok, hl, hr]
    simp [supp, units, wt, hE.one]
  have key := sum_eq_gas hrefl' hsymm' (cl q) S₂ hne hsΛ h0
    (wgt_union hrefl' hsymm hsymm' hq hE v hK hP Λ)
    (fun Z => wt (fun l => wt v (Λ.filter fun i => q i = l)) (Λ.image q \ Z))
  refine Eq.trans ?_ key
  -- 展开 `∏ (c ṽ + P)`
  have e0 : ∀ 𝒴 : Finset (Finset ι), wt (fun i => c (v i) + P i) (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, K Y =
      ∑ 𝒟 ∈ (Λ \ U 𝒴).powerset, c (wt v ((Λ \ U 𝒴) \ 𝒟)) *
        ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i) := by
    intro 𝒴
    have h1 : wt (fun i => c (v i) + P i) (Λ \ U 𝒴) =
        ∑ 𝒟 ∈ (Λ \ U 𝒴).powerset, (∏ i ∈ 𝒟, P i) * c (wt v ((Λ \ U 𝒴) \ 𝒟)) := by
      simp only [wt, add_comm (c _), prod_add, map_prod]
    rw [h1, sum_mul]
    exact sum_congr rfl fun 𝒟 _ => by ring
  have eI : ∀ 𝒴 ∈ fams T Λ, ∀ 𝒟 ∈ (Λ \ U 𝒴).powerset, Int (c (wt v ((Λ \ U 𝒴) \ 𝒟)) *
      ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i)) := fun 𝒴 h𝒴 𝒟 h𝒟 =>
    hE.int_const _ (hInt 𝒴 h𝒴 𝒟 (mem_powerset.1 h𝒟))
  have e1 : ∀ 𝒴 ∈ fams T Λ, 𝔼 (wt (fun i => c (v i) + P i) (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, K Y) =
      ∑ 𝒟 ∈ (Λ \ U 𝒴).powerset, wt v ((Λ \ U 𝒴) \ 𝒟) *
        𝔼 ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i) := by
    intro 𝒴 h𝒴
    rw [e0, hE.sum _ _ (eI 𝒴 h𝒴)]
    exact sum_congr rfl fun 𝒟 _ => hE.const _ _
  change 𝔼 (∑ 𝒴 ∈ fams T Λ, wt (fun i => c (v i) + P i) (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, K Y) = _
  rw [hE.sum _ _ fun 𝒴 h𝒴 => by rw [e0]; exact hE.int_sum _ _ (eI 𝒴 h𝒴), sum_congr rfl e1,
    sum_sigma']
  symm
  have hzero : ∀ 𝒞 ∈ S₂.powerset, 𝒞 ∉ S₂.powerset.filter (Ok T) →
      wt (fun l => wt v (Λ.filter fun i => q i = l)) (Λ.image q \ supp (cl q) 𝒞) *
        wgt q T Λ 𝔼 v K P 𝒞 = 0 := by
    intro 𝒞 h1 h2
    rw [wgt, if_neg fun h => h2 (mem_filter.2 ⟨h1, h⟩), mul_zero]
  rw [← sum_subset (filter_subset _ _) hzero]
  refine sum_nbij' (fun 𝒞 => ⟨𝒞.toLeft, 𝒞.toRight⟩) (fun p => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro 𝒞 h𝒞
    simp only [mem_filter, mem_powerset, hS₂, subset_disjSum] at h𝒞
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h𝒞
    simp only [mem_sigma, mem_fams, mem_powerset]
    exact ⟨⟨fun Y hY => (mem_polys.1 (h1 hY)).1, fun Y hY => (mem_polys.1 (h1 hY)).2, h3⟩,
      fun i hi => mem_sdiff.2 ⟨h2 hi, disjoint_left.1 h4 hi⟩⟩
  · rintro ⟨𝒴, 𝒟⟩ hp
    simp only [mem_sigma, mem_fams, mem_powerset] at hp
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp
    simp only [mem_filter, mem_powerset, hS₂, subset_disjSum, toLeft_disjSum, toRight_disjSum, Ok]
    exact ⟨⟨fun Y hY => mem_polys.2 ⟨h0 Y hY, h1.1 Y hY⟩, h2.trans sdiff_subset⟩, h1.2,
      disjoint_left.2 fun i hi => (mem_sdiff.1 (h2 hi)).2⟩
  · intro 𝒞 _; exact toLeft_disjSum_toRight
  · rintro ⟨𝒴, 𝒟⟩ _; simp only [toLeft_disjSum, toRight_disjSum]
  · intro 𝒞 h𝒞
    have hok := (mem_filter.1 h𝒞).2
    have hoc := hsupp 𝒞 (mem_powerset.1 (mem_filter.1 h𝒞).1)
    rw [wgt, if_pos hok]
    have h1 : wt (fun l => wt v (Λ.filter fun i => q i = l)) (Λ.image q \ supp (cl q) 𝒞) =
        wt v (Λ \ units q Λ (supp (cl q) 𝒞)) := by
      have h2 : Λ \ units q Λ (supp (cl q) 𝒞) =
          (Λ.image q \ supp (cl q) 𝒞).biUnion fun l => Λ.filter fun i => q i = l := by
        ext i
        simp only [units, mem_sdiff, mem_filter, mem_biUnion, mem_image]
        constructor
        · rintro ⟨hi, h⟩; exact ⟨q i, ⟨⟨i, hi, rfl⟩, fun h' => h ⟨hi, h'⟩⟩, hi, rfl⟩
        · rintro ⟨l, ⟨_, h⟩, hi, rfl⟩; exact ⟨hi, fun h' => h h'.2⟩
      rw [h2]
      refine (prod_biUnion fun l _ l' _ hne => ?_).symm
      exact disjoint_left.2 fun i hi hi' =>
        hne ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
    have h3 : (Λ \ U 𝒞.toLeft) \ 𝒞.toRight = (Λ \ units q Λ (supp (cl q) 𝒞)) ∪
        (units q Λ (supp (cl q) 𝒞) \ occ 𝒞) := by
      ext i
      have h4 : i ∈ occ 𝒞 → q i ∈ supp (cl q) 𝒞 := mem_supp_cl
      have h5 : i ∈ occ 𝒞 ↔ i ∈ U 𝒞.toLeft ∨ i ∈ 𝒞.toRight := mem_union
      simp only [units, mem_sdiff, mem_union, mem_filter]
      tauto
    have h6 : Disjoint (Λ \ units q Λ (supp (cl q) 𝒞)) (units q Λ (supp (cl q) 𝒞) \ occ 𝒞) :=
      disjoint_left.2 fun i hi hi' => (mem_sdiff.1 hi).2 (mem_sdiff.1 hi').1
    simp only
    rw [h1, h3, wt_union v h6]
    ring

/-- **一步重整化群的代数恒等式**：涨落积分、重新分块、抽取合在一起，
`𝔼 𝒵[ṽ + P, K] = 𝒵'[w', ℰ(𝒮, F)]`（[2] 第 3、4 节的组合内容；`F₀` 可并入 `f`）。 -/
theorem rg_step {T' : κ → κ → Prop} (hrefl' : ∀ x, T' x x) (hsymm : ∀ x y, T x y → T y x)
    (hsymm' : ∀ x y, T' x y → T' y x) (hq : ∀ x y, T x y → T' (q x) (q y)) {c : R' →+* R}
    {𝔼 : R → R'} {Int : R → Prop} {Loc : Finset κ → Subring R} (hE : Fluct T' c 𝔼 Int Loc)
    (v : ι → R') {K : Finset ι → R} {P : ι → R} (hK : ∀ X, K X ∈ Loc (X.image q))
    (hP : ∀ i, P i ∈ Loc {q i}) (Λ : Finset ι)
    (hInt : ∀ 𝒴 ∈ fams T Λ, ∀ 𝒟 ⊆ Λ \ U 𝒴, Int ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i))
    {f fi : Finset κ → κ → R'} (hf : ∀ W l, f W l * fi W l = 1) {S : Finset (Finset κ)}
    (hS : ∀ W ∈ S, W.Nonempty) (hSΛ : ∀ W ∈ S, W ⊆ Λ.image q) :
    𝔼 (gasOn T Λ (fun i => c (v i) + P i) K) =
      gasOn T' (Λ.image q) (newW (fun l => wt v (Λ.filter fun i => q i = l)) f S)
        (extr T' (Λ.image q) (fun l => wt v (Λ.filter fun i => q i = l))
          (𝒮 q T T' Λ 𝔼 v K P) f fi S) := by
  rw [reblock hrefl' hsymm hsymm' hq hE v hK hP Λ hInt, extraction hrefl' hsymm' _ _ hf hS hSΛ]

end

end Reblock

end ConformalPhi4
