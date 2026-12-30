/-
可变尺度的铺砌（§15.3 的水平族，§15.4 的 `𝒯_i`）。

块是 `(j, a)`：以 `L^j a` 为中心、边长 `L^j` 的闭方体，`L` 为奇数。`Ω_j` 是有限个 `L^j`-块的集合
（记它们的位置）。分离条件 (15.4) 写成：`Ω_{j+1}` 的块周围 `10 L` 个 `L^j`-块以内都属于 `Ω_j`。
（`Ω_0` 是包含一切有关的块的有限箱子，在文稿中是 `ℝ³`。）
-/
import ConformalPhi4.NumStep
import ConformalPhi4.Gain
import ConformalPhi4.Lattice

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Tiling

open Step ConformalPhi4.Lattice Cluster

/-- 块 `(j, a)`。 -/
@[ext] structure Blk where
  /-- 层 -/
  lev : ℕ
  /-- 位置 -/
  pos : Fin 3 → ℤ

open Classical in
section

variable (L : ℕ)

/-- 边长。 -/
def side (x : Blk) : ℤ := (L : ℤ) ^ x.lev

/-- 中心。 -/
def ctr (x : Blk) (i : Fin 3) : ℤ := (L : ℤ) ^ x.lev * x.pos i

/-- 两个闭方体相交。 -/
def Tch (x y : Blk) : Prop := ∀ i, 2 * |ctr L x i - ctr L y i| ≤ side L x + side L y

/-- `x ⊆ y`（作为方体）。 -/
def Sub (x y : Blk) : Prop := ∀ i, 2 * |ctr L x i - ctr L y i| ≤ side L y - side L x

variable {L}

lemma side_pos (hL : 0 < L) (x : Blk) : 0 < side L x := by unfold side; positivity

lemma tch_refl (hL : 0 < L) (x : Blk) : Tch L x x := fun i => by
  have := side_pos hL x; simp only [sub_self, abs_zero, mul_zero]; linarith

lemma tch_symm {x y : Blk} (h : Tch L x y) : Tch L y x := fun i => by
  rw [abs_sub_comm, add_comm]; exact h i

lemma sub_refl (x : Blk) : Sub L x x := fun i => by simp

lemma tch_mono {x y x' y' : Blk} (hx : Sub L x x') (hy : Sub L y y') (h : Tch L x y) :
    Tch L x' y' := fun i => by
  have h1 := hx i; have h2 := hy i; have h3 := h i
  have h4 := abs_sub_le (ctr L x' i) (ctr L x i) (ctr L y' i)
  have h5 := abs_sub_le (ctr L x i) (ctr L y i) (ctr L y' i)
  rw [abs_sub_comm (ctr L x' i) (ctr L x i)] at h4
  linarith

/-- 同一层的块：接触就是位置相差不超过 1。 -/
lemma tch_same (hL : 0 < L) (j : ℕ) (a b : Fin 3 → ℤ) : Tch L ⟨j, a⟩ ⟨j, b⟩ ↔ Touch a b := by
  have hp : (0 : ℤ) < (L : ℤ) ^ j := by positivity
  refine forall_congr' fun i => ?_
  simp only [ctr, side]
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- 上一层的块。 -/
def up (x : Blk) : Blk := ⟨x.lev + 1, par L x.pos⟩

lemma par_bound (hL : Odd L) (n : ℤ) : 2 * |n - L * ((n + (L : ℤ) / 2) / L)| ≤ L - 1 := by
  obtain ⟨m, hm⟩ := hL
  have hLp : (0 : ℤ) < L := by omega
  have h1 := Int.emod_add_mul_ediv (n + (L : ℤ) / 2) L
  have h2 := Int.emod_nonneg (n + (L : ℤ) / 2) hLp.ne'
  have h3 := Int.emod_lt_of_pos (n + (L : ℤ) / 2) hLp
  have h4 : (L : ℤ) / 2 = m := by omega
  rw [h4] at h1 h2 h3 ⊢
  have h5 : |n - L * ((n + m) / L)| ≤ m := abs_le.2 ⟨by linarith, by push_cast [hm] at *; linarith⟩
  push_cast [hm] at *; linarith

lemma sub_up (hL : Odd L) (x : Blk) : Sub L x (up (L := L) x) := fun i => by
  have hp : (0 : ℤ) < (L : ℤ) ^ x.lev := by have := hL.pos; positivity
  have h := par_bound hL (x.pos i)
  simp only [ctr, side, up, par]
  have h1 : (L : ℤ) ^ x.lev * x.pos i - (L : ℤ) ^ (x.lev + 1) * ((x.pos i + (L : ℤ) / 2) / L) =
      (L : ℤ) ^ x.lev * (x.pos i - L * ((x.pos i + (L : ℤ) / 2) / L)) := by ring
  rw [h1, abs_mul, abs_of_pos hp, pow_succ]
  nlinarith

/-- 水平族：`Ω_{j+1}` 的块周围 `10 L` 以内的 `L^j`-块都在 `Ω_j` 中（即 (15.4)）。 -/
structure Levels (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) : Prop where
  odd : Odd L
  large : 180 ≤ L
  nest : ∀ j, ∀ a ∈ Om (j + 1), ∀ b, (∀ i, |b i - L * a i| ≤ 10 * L) → b ∈ Om j

variable {Om : ℕ → Finset (Fin 3 → ℤ)}

/-- 冻结块：第 `j < i` 层，不含于 `Ω_{j+1}`。 -/
noncomputable def fz (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) : Finset Blk :=
  (range i).biUnion fun j => ((Om j).filter fun a => par L a ∉ Om (j + 1)).image (Blk.mk j)

/-- 活跃块。 -/
noncomputable def act (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) : Finset Blk := (Om i).image (Blk.mk i)

/-- 铺砌 `𝒯_i`。 -/
noncomputable def tl (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) : Finset Blk := fz L Om i ∪ act Om i

/-- 要并成 `L`-块的块。 -/
noncomputable def mg (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) : Finset Blk :=
  ((Om i).filter fun a => par L a ∈ Om (i + 1)).image (Blk.mk i)

/-- 第 `i` 步的闭包映射。 -/
noncomputable def cls (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) (x : Blk) : Blk :=
  if x.lev = i ∧ par L x.pos ∈ Om (i + 1) then up (L := L) x else x

lemma mem_fz {i : ℕ} {x : Blk} : x ∈ fz L Om i ↔ x.lev < i ∧ x.pos ∈ Om x.lev ∧ par L x.pos ∉ Om (x.lev + 1) := by
  obtain ⟨j, a⟩ := x
  simp only [fz, mem_biUnion, mem_range, mem_image, mem_filter, Blk.mk.injEq]
  constructor
  · rintro ⟨j', hj', a', h, rfl, rfl⟩; exact ⟨hj', h⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, h1, a, h2, rfl, rfl⟩

lemma mem_act {i : ℕ} {x : Blk} : x ∈ act Om i ↔ x.lev = i ∧ x.pos ∈ Om i := by
  obtain ⟨j, a⟩ := x
  simp only [act, mem_image, Blk.mk.injEq]
  constructor
  · rintro ⟨a', h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨a, h, rfl, rfl⟩

lemma mem_mg {i : ℕ} {x : Blk} : x ∈ mg L Om i ↔ x.lev = i ∧ x.pos ∈ Om i ∧ par L x.pos ∈ Om (i + 1) := by
  obtain ⟨j, a⟩ := x
  simp only [mg, mem_image, mem_filter, Blk.mk.injEq]
  constructor
  · rintro ⟨a', h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨a, h, rfl, rfl⟩

lemma mem_tl {i : ℕ} {x : Blk} : x ∈ tl L Om i ↔ x ∈ fz L Om i ∨ x ∈ act Om i := mem_union

lemma cls_mg {i : ℕ} {x : Blk} (hx : x ∈ mg L Om i) : cls L Om i x = up (L := L) x := by
  obtain ⟨h1, _, h3⟩ := mem_mg.1 hx
  rw [cls, if_pos ⟨h1, h3⟩]

lemma cls_not_mg {i : ℕ} {x : Blk} (hx : x ∈ tl L Om i) (hn : x ∉ mg L Om i) :
    cls L Om i x = x := by
  rw [cls, if_neg]
  rintro ⟨h1, h2⟩
  rcases mem_tl.1 hx with h | h
  · exact absurd (mem_fz.1 h).1 (by omega)
  · exact hn (mem_mg.2 ⟨h1, (mem_act.1 h).2, h2⟩)

/-- `Ω_{j+1}` 的块的子块都在 `Ω_j` 中。 -/
lemma Levels.child (h : Levels L Om) {j : ℕ} {b : Fin 3 → ℤ} (hb : par L b ∈ Om (j + 1)) :
    b ∈ Om j := by
  refine h.nest j _ hb b fun i => ?_
  have h1 := par_bound h.odd (b i)
  have h2 : |b i - L * par L b i| = |b i - L * ((b i + (L : ℤ) / 2) / L)| := rfl
  have h3 := h.large
  have h4 : (180 : ℤ) ≤ L := by exact_mod_cast h3
  rw [h2]; linarith

/-- `L`-块的中心子块。 -/
lemma par_mul (hL : 0 < L) (a : Fin 3 → ℤ) : par L (fun i => L * a i) = a := by
  funext i
  have hLp : (0 : ℤ) < L := by exact_mod_cast hL
  simp only [par]
  rw [add_comm, Int.add_mul_ediv_left _ _ hLp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

lemma image_mg (h : Levels L Om) (i : ℕ) : (mg L Om i).image (cls L Om i) = act Om (i + 1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [cls_mg hy]
    obtain ⟨h1, _, h3⟩ := mem_mg.1 hy
    exact mem_act.2 ⟨by simp [up, h1], h3⟩
  · intro hx
    obtain ⟨h1, h2⟩ := mem_act.1 hx
    have hp := par_mul h.odd.pos x.pos
    have hy : (⟨i, fun k => (L : ℤ) * x.pos k⟩ : Blk) ∈ mg L Om i :=
      mem_mg.2 ⟨rfl, h.child (by rw [hp]; exact h2), by rw [hp]; exact h2⟩
    refine mem_image.2 ⟨_, hy, ?_⟩
    rw [cls_mg hy]
    exact Blk.ext h1.symm hp

/-- 下一步的铺砌。 -/
lemma image_tl (h : Levels L Om) (i : ℕ) : (tl L Om i).image (cls L Om i) = tl L Om (i + 1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    by_cases hm : y ∈ mg L Om i
    · exact mem_tl.2 (Or.inr (image_mg h i ▸ mem_image_of_mem _ hm))
    · rw [cls_not_mg hy hm]
      refine mem_tl.2 (Or.inl (mem_fz.2 ?_))
      rcases mem_tl.1 hy with h1 | h1
      · obtain ⟨h2, h3⟩ := mem_fz.1 h1; exact ⟨by omega, h3⟩
      · obtain ⟨h2, h3⟩ := mem_act.1 h1
        subst h2
        exact ⟨by omega, h3, fun h4 => hm (mem_mg.2 ⟨rfl, h3, h4⟩)⟩
  · intro hx
    rcases mem_tl.1 hx with h1 | h1
    · obtain ⟨h2, h3, h4⟩ := mem_fz.1 h1
      have h5 : x ∈ tl L Om i := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h6 | h6
        · exact mem_tl.2 (Or.inl (mem_fz.2 ⟨h6, h3, h4⟩))
        · exact mem_tl.2 (Or.inr (mem_act.2 ⟨h6, h6 ▸ h3⟩))
      refine mem_image.2 ⟨x, h5, cls_not_mg h5 fun h6 => h4 ?_⟩
      obtain ⟨h7, _, h8⟩ := mem_mg.1 h6
      rw [h7]; exact h8
    · rw [← image_mg h i] at h1
      refine image_subset_image ?_ h1
      intro y hy
      obtain ⟨h2, h3, _⟩ := mem_mg.1 hy
      exact mem_tl.2 (Or.inr (mem_act.2 ⟨h2, h3⟩))

/-! ### 一步的几何条件 -/

lemma sub_cls (h : Levels L Om) (i : ℕ) (x : Blk) : Sub L x (cls L Om i x) := by
  unfold cls; split_ifs
  · exact sub_up h.odd x
  · exact sub_refl x

lemma sub_trans {x y z : Blk} (h1 : Sub L x y) (h2 : Sub L y z) : Sub L x z := fun i => by
  have h3 := h1 i; have h4 := h2 i
  have h5 := abs_sub_le (ctr L x i) (ctr L y i) (ctr L z i)
  linarith

lemma iter_up (h : Levels L Om) (x : Blk) (d : ℕ) :
    ((up (L := L))^[d] x).lev = x.lev + d ∧ Sub L x ((up (L := L))^[d] x) := by
  induction d with
  | zero => exact ⟨rfl, sub_refl x⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨by simp only [up, ih.1]; omega, sub_trans ih.2 (sub_up h.odd _)⟩

lemma descend (h : Levels L Om) (x : Blk) (d : ℕ)
    (hd : ((up (L := L))^[d + 1] x).pos ∈ Om (x.lev + (d + 1))) : par L x.pos ∈ Om (x.lev + 1) := by
  induction d with
  | zero => simpa [up] using hd
  | succ d ih =>
    refine ih ?_
    rw [Function.iterate_succ_apply'] at hd
    exact h.child hd

/-- 冻结块与新的 `L`-块不接触。 -/
lemma not_tch_fz (h : Levels L Om) {i : ℕ} {x n : Blk} (hx : x ∈ fz L Om i)
    (hn : n ∈ act Om (i + 1)) : ¬ Tch L x n := by
  intro ht
  obtain ⟨h1, _, h3⟩ := mem_fz.1 hx
  obtain ⟨h4, h5⟩ := mem_act.1 hn
  obtain ⟨d, hd⟩ : ∃ d, i = x.lev + (d + 1) := ⟨i - x.lev - 1, by omega⟩
  refine h3 (descend h x d ?_)
  obtain ⟨h6, h7⟩ := iter_up h x (d + 1)
  set y := (up (L := L))^[d + 1] x with hy
  have h8 : Tch L y n := tch_mono h7 (sub_refl n) ht
  have hL := h.large
  have hL' : (180 : ℤ) ≤ L := by exact_mod_cast hL
  rw [← hd]
  refine h.nest i n.pos h5 y.pos fun k => ?_
  have hp : (0 : ℤ) < (L : ℤ) ^ i := by positivity
  have h9 := h8 k
  simp only [ctr, side, h6, h4, ← hd] at h9
  have h10 : (L : ℤ) ^ i * y.pos k - (L : ℤ) ^ (i + 1) * n.pos k =
      (L : ℤ) ^ i * (y.pos k - L * n.pos k) := by ring
  rw [h10, abs_mul, abs_of_pos hp, pow_succ] at h9
  by_contra hc; push Not at hc
  nlinarith

/-- 以 `c` 为中心、半径 `R` 的箱子。 -/
noncomputable def box (c : Fin 3 → ℤ) (R : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun k => Icc (c k - R) (c k + R)

lemma mem_box {c a : Fin 3 → ℤ} {R : ℕ} : a ∈ box c R ↔ ∀ k, |a k - c k| ≤ R := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, abs_le]
  exact forall_congr' fun k => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

lemma card_box (c : Fin 3 → ℤ) (R : ℕ) : (box c R).card = (2 * R + 1) ^ 3 := by
  have h1 : ∀ k : Fin 3, (Icc (c k - R) (c k + R)).card = 2 * R + 1 := fun k => by
    rw [Int.card_Icc]; omega
  rw [box, Fintype.card_piFinset]
  simp [h1]

/-- 块在第 `i` 层坐标中的中心。 -/
def crd (L i : ℕ) (x : Blk) (k : Fin 3) : ℤ := if x.lev = i then x.pos k else L * x.pos k

lemma crd_near (h : Levels L Om) {i : ℕ} {x y : Blk} (hx : x.lev = i ∨ x.lev = i + 1)
    (hy : y.lev = i ∨ y.lev = i + 1) (ht : Tch L x y) (k : Fin 3) :
    |crd L i y k - crd L i x k| ≤ L := by
  have hL' : (180 : ℤ) ≤ L := by exact_mod_cast h.large
  have hp : (0 : ℤ) < (L : ℤ) ^ i := by positivity
  have hc : ∀ z : Blk, (z.lev = i ∨ z.lev = i + 1) → ctr L z k = (L : ℤ) ^ i * crd L i z k ∧
      side L z ≤ (L : ℤ) ^ i * L := by
    rintro ⟨j, a⟩ (rfl | rfl)
    · simp only [ctr, side, crd, if_true, true_and]; nlinarith
    · have : ¬ (i + 1 = i) := by omega
      simp only [ctr, side, crd, if_neg this, pow_succ]
      exact ⟨by ring, le_rfl⟩
  have h1 := ht k
  obtain ⟨h2, h3⟩ := hc x hx
  obtain ⟨h4, h5⟩ := hc y hy
  rw [h2, h4, ← mul_sub, abs_mul, abs_of_pos hp] at h1
  rw [abs_sub_comm]
  by_contra hcon; push Not at hcon
  nlinarith

/-- 相邻两层中与 `x` 接触的块数。 -/
lemma card_tch_le (h : Levels L Om) {i : ℕ} {x : Blk} (hx : x.lev = i ∨ x.lev = i + 1) {S : Finset Blk}
    (hS : ∀ y ∈ S, (y.lev = i ∨ y.lev = i + 1) ∧ Tch L x y) : S.card ≤ 2 * (2 * L + 1) ^ 3 := by
  have h1 : S ⊆ (box (crd L i x) L).biUnion fun a =>
      {⟨i, a⟩} ∪ ((box (crd L i x) L).filter fun b => b = a ∧ ∀ k, (L : ℤ) ∣ b k).image
        fun b => ⟨i + 1, fun k => b k / L⟩ := by
    intro y hy
    obtain ⟨h2, h3⟩ := hS y hy
    have h4 : crd L i y ∈ box (crd L i x) L := mem_box.2 (crd_near h hx h2 h3)
    refine mem_biUnion.2 ⟨crd L i y, h4, ?_⟩
    have hLp : (0 : ℤ) < L := by exact_mod_cast h.odd.pos
    obtain ⟨j, a⟩ := y
    rcases h2 with h2 | h2 <;> simp only at h2 <;> subst h2
    · refine mem_union_left _ (mem_singleton.2 (Blk.ext rfl ?_))
      funext k; simp [crd]
    · have hne : ¬ (i + 1 = i) := by omega
      refine mem_union_right _ (mem_image.2 ⟨crd L i ⟨i + 1, a⟩, mem_filter.2 ⟨h4, rfl, fun k => ?_⟩,
        Blk.ext rfl ?_⟩)
      · simp [crd]
      · funext k
        simp only [crd, if_neg hne]
        exact Int.mul_ediv_cancel_left _ hLp.ne'
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _a ∈ box (crd L i x) L, 2 := sum_le_sum fun a _ => by
        refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le (card_image_le.trans (?_ : _ ≤ 1)))
        refine (card_le_card (t := {a}) fun b hb => ?_).trans (card_singleton _).le
        exact mem_singleton.2 (mem_filter.1 hb).2.1
    _ = _ := by rw [sum_const, card_box, Nat.nsmul_eq_mul, mul_comm]

/-- 几何常数：接触的块数、小集的个数。 -/
def Dg (L : ℕ) : ℕ := 2 * (2 * L + 1) ^ 3 + 2 ^ (2 * 14 + 1) ^ 3

/-- **第 `i` 步的几何。** -/
theorem geom (h : Levels L Om) (i : ℕ) :
    Geom (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i) (Dg L) where
  refl := tch_refl h.odd.pos
  symm := fun _ _ => tch_symm
  map := fun x y => tch_mono (sub_cls h i x) (sub_cls h i y)
  fz_sub := subset_union_left
  u_sub := fun x hx => by
    obtain ⟨h1, h2, _⟩ := mem_mg.1 hx
    exact mem_tl.2 (Or.inr (mem_act.2 ⟨h1, h2⟩))
  fz_u := disjoint_left.2 fun x hx hx' => by
    have h1 := (mem_fz.1 hx).1
    have h2 := (mem_mg.1 hx').1
    omega
  fix := fun x hx hn => cls_not_mg hx hn
  sep := fun x hx hn h1 => by
    have h2 : x ∈ act Om (i + 1) := by
      have := image_mg h i
      rw [this] at h1; exact h1
    have h3 := (mem_act.1 h2).1
    rcases mem_tl.1 hx with h4 | h4
    · have := (mem_fz.1 h4).1; omega
    · have := (mem_act.1 h4).1; omega
  far := fun x hx n hn => not_tch_fz h hx (by
    rw [← image_mg h i]; exact hn)
  deg_nonneg := Nat.cast_nonneg _
  deg := by
    intro x hx
    have key : ∀ y ∈ (tl L Om i).image (cls L Om i) \ fz L Om i, y.lev = i ∨ y.lev = i + 1 := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      have h1' : y ∈ tl L Om (i + 1) := by rw [← image_tl h i]; exact h1
      rcases mem_tl.1 h1' with h3 | h3
      · obtain ⟨h4, h5⟩ := mem_fz.1 h3
        left
        by_contra hne
        exact h2 (mem_fz.2 ⟨by omega, h5⟩)
      · exact Or.inr (mem_act.1 h3).1
    have h1 := card_tch_le h (key x hx)
      (S := ((tl L Om i).image (cls L Om i) \ fz L Om i).filter (Tch L x)) fun y hy =>
        ⟨key y (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩
    have h2 : 2 * (2 * L + 1) ^ 3 ≤ Dg L := Nat.le_add_right _ _
    exact_mod_cast h1.trans h2
  fib := by
    intro n hn
    have h1 := card_tch_le h (i := i) (x := n) (Or.inr (by
        have : n ∈ act Om (i + 1) := by rw [← image_mg h i]; exact hn
        exact (mem_act.1 this).1))
      (S := (mg L Om i).filter fun x => cls L Om i x = n) fun y hy => by
        obtain ⟨h2, h3⟩ := mem_filter.1 hy
        refine ⟨Or.inl (mem_mg.1 h2).1, ?_⟩
        rw [← h3]
        exact tch_mono (sub_cls h i y) (sub_refl y) (tch_refl h.odd.pos y)
    have h2 : 2 * (2 * L + 1) ^ 3 ≤ Dg L := Nat.le_add_right _ _
    exact_mod_cast h1.trans h2

end

end Tiling

end ConformalPhi4
