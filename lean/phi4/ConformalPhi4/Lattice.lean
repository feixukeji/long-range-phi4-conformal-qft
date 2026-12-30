/-
`ℤ³` 上的块几何：引理 9.1(a) 与 (15.12) 用到的两条。

  * `card_closure_le`：接触连通的 `X`，`|X| ≥ 9`，`L ≥ 180` 时 `9 |L⁻¹X̄^L| ≤ 8 |X|`；
  * `card_ge_of_far`：连通集若含 `x` 与一个离 `x` 不小于 `r` 的点，则它在离 `x` 小于 `r` 处至少有 `r` 个点
    （允许远处的点属于别的尺度，所以陈述成一般的“高度函数”形式）。
-/
import ConformalPhi4.Walk

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Lattice

open Cluster

/-- 两个单位块接触（含棱、顶点）。 -/
def Touch (x y : Fin 3 → ℤ) : Prop := ∀ i, |x i - y i| ≤ 1

lemma touch_refl (x : Fin 3 → ℤ) : Touch x x := fun i => by simp

lemma touch_symm {x y : Fin 3 → ℤ} (h : Touch x y) : Touch y x := fun i => by
  rw [abs_sub_comm]; exact h i

/-- `x` 所在的 `L`-块（`L` 为奇数时中心在 `Lℤ³`）。 -/
def par (L : ℤ) (x : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => (x i + L / 2) / L

lemma par_near {L : ℤ} (hL : 0 < L) {a b : ℤ} (h : |a - b| ≤ L - 1) :
    |(a + L / 2) / L - (b + L / 2) / L| ≤ 1 := by
  rw [abs_le] at h ⊢
  have h1 := Int.emod_add_mul_ediv (a + L / 2) L
  have h2 := Int.emod_add_mul_ediv (b + L / 2) L
  have h3 := Int.emod_nonneg (a + L / 2) hL.ne'
  have h4 := Int.emod_lt_of_pos (a + L / 2) hL
  have h5 := Int.emod_nonneg (b + L / 2) hL.ne'
  have h6 := Int.emod_lt_of_pos (b + L / 2) hL
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

lemma par_touch {L : ℤ} (hL : 1 < L) {x y : Fin 3 → ℤ} (h : Touch x y) :
    Touch (par L x) (par L y) := fun i => par_near (by linarith) ((h i).trans (by linarith))

/-- 两两接触的块至多 8 个。 -/
lemma card_le_eight {S : Finset (Fin 3 → ℤ)} (h : ∀ x ∈ S, ∀ y ∈ S, Touch x y) : S.card ≤ 8 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hm : ∀ i : Fin 3, ∃ m, ∀ x ∈ S, x i ∈ Icc m (m + 1) := by
    intro i
    obtain ⟨a, ha, hmin⟩ := exists_min_image S (fun x => x i) hne
    refine ⟨a i, fun x hx => mem_Icc.2 ⟨hmin x hx, ?_⟩⟩
    have := (abs_le.1 (h x hx a ha i)).2
    linarith
  choose m hm using hm
  have hsub : S ⊆ Fintype.piFinset fun i => Icc (m i) (m i + 1) := fun x hx =>
    Fintype.mem_piFinset.2 fun i => hm i x hx
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Icc (m i) (m i + 1)).card = 2 := fun i => by
    rw [Int.card_Icc]; omega
  simp [h1]

lemma chain_near : ∀ l : List (Fin 3 → ℤ), l.IsChain Touch → ∀ x ∈ l, ∀ y ∈ l, ∀ i,
    |x i - y i| ≤ (l.length : ℤ) - 1 := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a l ih =>
    intro hl
    have ih' := ih hl.tail
    have hhead : ∀ y ∈ l, ∀ i, |a i - y i| ≤ (l.length : ℤ) := by
      intro y hy i
      cases l with
      | nil => simp at hy
      | cons b l =>
        have h1 := (List.isChain_cons_cons.1 hl).1 i
        have h2 := ih' b List.mem_cons_self y hy i
        have h3 := abs_sub_le (a i) (b i) (y i)
        linarith
    intro x hx y hy i
    rw [List.length_cons]; push_cast
    have h0 : (0 : ℤ) ≤ l.length := Int.natCast_nonneg _
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · simp
    · linarith [hhead y hy' i]
    · rw [abs_sub_comm]; linarith [hhead x hx' i]
    · linarith [ih' x hx' y hy' i]

/-- **取 `L`-闭包时块数的减少。** -/
theorem card_closure_le {L : ℕ} (hL : 180 ≤ L) {X : Finset (Fin 3 → ℤ)} (hX : Conn Touch X)
    (h9 : 9 ≤ X.card) : 9 * (X.image (par L)).card ≤ 8 * X.card := by
  have h := Walk.card_image_le (T := Touch) (fun _ _ => touch_symm) (par L) (m := L) (N := 8)
    (by omega) (fun l hl hlen => card_le_eight fun x hx y hy => ?_) hX
  · have h1 : (2 * X.card - 1) / L ≤ (2 * X.card - 1) / 180 := Nat.div_le_div_left hL (by norm_num)
    have h2 : (X.image (par L)).card ≤ 8 * ((2 * X.card - 1) / 180 + 1) := by
      refine le_trans ?_ (h.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ h1)))
      exact le_of_eq (by congr!)
    omega
  · simp only [List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    intro i
    refine par_near (by exact_mod_cast (by omega : 0 < L)) ?_
    have h1 := chain_near l hl a ha b hb i
    have h2 : (l.length : ℤ) ≤ L := by exact_mod_cast hlen
    linarith

open Classical in
/-- 接触连通的集合中，高度 `d`（接触的两点至多差 1）从 `0` 走到 `≥ r`，则每个中间高度都出现，
所以高度 `< r` 的点至少有 `r` 个。 -/
theorem card_ge_of_far {ι : Type*} {T : ι → ι → Prop} {X : Finset ι} (hX : Conn T X)
    (d : ι → ℕ) (hd : ∀ x ∈ X, ∀ y ∈ X, T x y → d y ≤ d x + 1) {x y : ι} (hx : x ∈ X)
    (hx0 : d x = 0) (hy : y ∈ X) {r : ℕ} (hyr : r ≤ d y) :
    r ≤ (X.filter fun z => d z < r).card := by
  have key : ∀ k < r, ∃ z ∈ X, d z = k := by
    intro k hk
    by_contra hno
    push Not at hno
    have h1 := hX.2 (X.filter fun z => d z < k) (filter_subset _ _) ?_ ?_
    · have h2 : y ∈ X.filter fun z => d z < k := by rw [h1]; exact hy
      have := (mem_filter.1 h2).2
      omega
    · refine ⟨x, mem_filter.2 ⟨hx, ?_⟩⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd hx0 (hno x hx)
      · omega
    · intro u hu v hv hvn huv
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      have h2 := hd u hu1 v hv huv
      have h3 : ¬ d v < k := fun h => hvn (mem_filter.2 ⟨hv, h⟩)
      exact hno v hv (by omega)
  have h2 : range r ⊆ (X.filter fun z => d z < r).image d := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := key k (mem_range.1 hk)
    exact mem_image_of_mem d (mem_filter.2 ⟨hz, mem_range.1 hk⟩)
  calc r = (range r).card := (card_range r).symm
    _ ≤ _ := (card_le_card h2).trans card_image_le

end Lattice

end ConformalPhi4
