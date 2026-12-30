/-
引理 15.6，数值部分：体的临界流的活动度对任意大的基 `𝖬` 有
`sup_Δ ∑_{X ∋ Δ} 𝖬^{|X|} ‖K_k(X)‖ ≤ a`，`a` 小。

`kb i X` 是第 `i` 步活动度的界：`|X| ≤ 8` 时用 [2] 的界 `κ₀`（附录 B 的 B5、B12），`|X| ≥ 9` 时由递推
`Step.kNew` 得到。取闭包使块数减少，`|X| ≥ 9` 的项有因子 `B⁹/𝖬`，`B = e⁴ C`。
-/
import ConformalPhi4.Bulk

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Tiling

open Step ConformalPhi4.Lattice Cluster Extraction ActBound

open Classical in
section

variable {L : ℕ}

/-- 第 `i` 层的聚合物。 -/
def IsPoly (L i : ℕ) (Z : Finset Blk) : Prop := Conn (Tch L) Z ∧ ∀ l ∈ Z, l.lev = i

/-- 体的活动度的数值界。 -/
noncomputable def kb (L : ℕ) (κ₀ C p ρ : ℝ) : ℕ → Finset Blk → ℝ
  | 0, _ => 0
  | i + 1, Z => if IsPoly L (i + 1) Z then
      if Z.card ≤ 8 then κ₀ else
        kNew (Tch L) (up (L := L)) (kids L (nb Z)) ∅ (kids L (nb Z)) (SmA L (nb Z)) C p ρ
          (kb L κ₀ C p ρ i) Z
    else 0

variable {κ₀ C p ρ : ℝ}

lemma kb_nonneg (hκ : 0 ≤ κ₀) (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) :
    ∀ i Z, 0 ≤ kb L κ₀ C p ρ i Z
  | 0, _ => le_rfl
  | i + 1, Z => by
    rw [kb]; split_ifs
    · exact hκ
    · exact kNew_nonneg hC hp hρ (kb_nonneg hκ hC hp hρ i) Z
    · exact le_rfl

lemma kb_small (hκ : 0 ≤ κ₀) {i : ℕ} {Z : Finset Blk} (h8 : Z.card ≤ 8) :
    kb L κ₀ C p ρ i Z ≤ κ₀ := by
  cases i with
  | zero => exact hκ
  | succ i => rw [kb]; split_ifs; exacts [le_rfl, hκ]

lemma kb_zero {i : ℕ} {Z : Finset Blk} (h : ¬ IsPoly L i Z) : kb L κ₀ C p ρ i Z = 0 := by
  cases i with
  | zero => rfl
  | succ i => rw [kb, if_neg h]

/-- 不同区域算出的几何在 `Z` 上一致。 -/
lemma agree_nb (hodd : Odd L) {i : ℕ} {Z A A' : Finset Blk} (hA : ∀ l ∈ A, l.lev = i + 1)
    (hA' : ∀ l ∈ A', l.lev = i + 1) (hZ : Z ⊆ A) (hZ' : Z ⊆ A') :
    AgreeG (up (L := L)) (up (L := L)) (kids L A) (kids L A') (SmA L A) (SmA L A') Z where
  sub := by rw [image_kids hodd hA]; exact hZ
  sub' := by rw [image_kids hodd hA']; exact hZ'
  mem := fun x => and_congr_left fun hx => by
    rw [mem_kids hodd hA, mem_kids hodd hA']
    exact ⟨fun _ => hZ' hx, fun _ => hZ hx⟩
  q_eq := fun _ _ _ => rfl
  small := fun W hW => by
    rw [mem_SmA, mem_SmA]
    exact and_congr_left fun _ => ⟨fun _ => hW.trans hZ', fun _ => hW.trans hZ⟩

lemma kNew_nb (hodd : Odd L) {i : ℕ} {Z A : Finset Blk} (hA : ∀ l ∈ A, l.lev = i + 1) (hZ : Z ⊆ A)
    (k : Finset Blk → ℝ) :
    kNew (Tch L) (up (L := L)) (kids L (nb Z)) ∅ (kids L (nb Z)) (SmA L (nb Z)) C p ρ k Z =
      kNew (Tch L) (up (L := L)) (kids L A) ∅ (kids L A) (SmA L A) C p ρ k Z := by
  have hn : ∀ l ∈ nb Z, l.lev = i + 1 := nb_lev fun l hl => hA l (hZ hl)
  refine kNew_local (agree_nb hodd hn hA (self_nb Z) hZ) (fun _ _ _ => Iff.rfl) (fun x hx hxZ => ?_)
    (fun l hl => ?_) C p ρ k
  · exact ⟨fun _ => (mem_kids hodd hA).2 (hZ hxZ), fun _ => hx⟩
  · rw [image_kids hodd hn, image_kids hodd hA]
    exact ⟨fun _ => hZ hl, fun _ => self_nb Z hl⟩

/-- 单个活动度取闭包后的权。 -/
lemma weight_bulk (hodd : Odd L) (hL : 180 ≤ L) {M : ℝ} (hC : 1 ≤ C)
    (hM : (Real.exp 4 * C) ^ 9 ≤ M) {i : ℕ} {X : Finset Blk} (hX : IsPoly L i X)
    (h9 : 9 ≤ X.card) :
    M * ((Real.exp 4 * M) ^ (X.image (up (L := L))).card * C ^ X.card) ≤
      (Real.exp 4 * C) ^ 9 * M ^ X.card := by
  set B := Real.exp 4 * C with hB
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hB1 : 1 ≤ B := by nlinarith
  have hM1 : 1 ≤ M := (one_le_pow₀ hB1).trans hM
  have h1 := clos_up hodd hL hX.2 hX.1 h9
  set n := X.card with hn
  set m := (X.image (up (L := L))).card with hm
  obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  have h2 : n ≤ 9 * (d + 1) := by omega
  calc M * ((Real.exp 4 * M) ^ m * C ^ n) = M * M ^ m * (Real.exp 4 ^ m * C ^ n) := by
        rw [mul_pow]; ring
    _ ≤ M * M ^ m * (B ^ 9 * M ^ d) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc Real.exp 4 ^ m * C ^ n ≤ Real.exp 4 ^ n * C ^ n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he4 (by omega)) (by positivity)
          _ = B ^ n := by rw [hB, mul_pow]
          _ ≤ B ^ (9 * (d + 1)) := pow_le_pow_right₀ hB1 h2
          _ = (B ^ 9) ^ d * B ^ 9 := by rw [pow_mul, pow_succ]
          _ ≤ M ^ d * B ^ 9 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM _) (by positivity)
          _ = _ := mul_comm _ _
    _ = _ := by rw [hd, pow_add, pow_succ]; ring

/-- 小性条件。 -/
structure Small156 (L : ℕ) (κ₀ C p ρ M a : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ₀
  C_ge : 1 ≤ C
  p_nonneg : 0 ≤ p
  ρ_nonneg : 0 ≤ ρ
  a_nonneg : 0 ≤ a
  M_ge : 4 * (Dg L * (Real.exp 4 * C) ^ 9) ≤ M
  small : Dg L * M ^ 8 * κ₀ + Dg L * (Dg L * ((Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀)) +
    Ex (Dg L) C p ρ M ≤ 3 / 4 * a
  Da : Dg L * a ≤ 1

lemma two_pow_le_Dg (L : ℕ) : 2 ^ (2 * 14 + 1) ^ 3 ≤ Dg L := Nat.le_add_left _ _

lemma one_le_Dg : (1 : ℝ) ≤ Dg L := by
  have : 1 ≤ Dg L := le_trans (Nat.one_le_two_pow) (Nat.le_add_left _ _)
  exact Nat.one_le_cast.2 this

/-- 按像点求和不超过按原像点求和。 -/
lemma sum_image_le (S : Finset Blk) (q : Blk → Blk) {g : Finset Blk → ℝ} (hg : ∀ X, 0 ≤ g X)
    (x : Blk) :
    ∑ X ∈ (polys S).filter (fun X => x ∈ X.image q), g X ≤
      ∑ y ∈ S.filter (fun y => q y = x), ∑ X ∈ S.powerset.filter (fun X => y ∈ X), g X := by
  have h1 : ∑ y ∈ S.filter (fun y => q y = x), ∑ X ∈ S.powerset.filter (fun X => y ∈ X), g X =
      ∑ X ∈ S.powerset, ∑ _y ∈ S.filter (fun y => q y = x ∧ y ∈ X), g X := by
    refine sum_comm' fun y X => ?_
    simp only [mem_filter]
    tauto
  rw [h1]
  refine (sum_le_sum fun X hX => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (fun X hX => mem_powerset.2 (mem_polys.1 (mem_filter.1 hX).1).1)
    fun X _ _ => sum_nonneg fun _ _ => hg X)
  obtain ⟨h2, h3⟩ := mem_filter.1 hX
  obtain ⟨y, hy, hq⟩ := mem_image.1 h3
  exact single_le_sum (f := fun _ => g X) (fun _ _ => hg X)
    (mem_filter.2 ⟨(mem_polys.1 h2).1 hy, hq, hy⟩)

attribute [local irreducible] Dg

/-- **引理 15.6，数值部分。** -/
theorem kb_sum (hodd : Odd L) (hL : 180 ≤ L) {M a : ℝ} (hs : Small156 L κ₀ C p ρ M a) :
    ∀ (i : ℕ) (A : Finset Blk), (∀ l ∈ A, l.lev = i) → ∀ x : Blk,
      ∑ Z ∈ A.powerset.filter (fun Z => x ∈ Z), M ^ Z.card * kb L κ₀ C p ρ i Z ≤ a := by
  have hD1 := one_le_Dg (L := L)
  have hC0 : 0 ≤ C := zero_le_one.trans hs.C_ge
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hB1 : 1 ≤ Real.exp 4 * C := by nlinarith [hs.C_ge]
  have hB9 : 1 ≤ (Real.exp 4 * C) ^ 9 := one_le_pow₀ hB1
  have hMB : (Real.exp 4 * C) ^ 9 ≤ M := by nlinarith [hs.M_ge]
  have hM1 : 1 ≤ M := hB9.trans hMB
  have hM0 : 0 < M := by linarith
  have hEx : 0 ≤ Ex (Dg L) C p ρ M := by
    unfold Ex; have := hs.p_nonneg; have := hs.ρ_nonneg; positivity
  have hkn := kb_nonneg (L := L) hs.κ_nonneg hC0 hs.p_nonneg hs.ρ_nonneg
  -- 小聚合物的个数
  have hcount : ∀ (i : ℕ) (S : Finset (Finset Blk)) (x : Blk),
      ((S.filter fun W => (IsPoly L i W ∧ W.card ≤ 8) ∧ x ∈ W).card : ℝ) ≤ Dg L := by
    intro i S x
    have h1 := card_small_le hodd.pos (i := i) (x := x)
      (S := S.filter fun W => (IsPoly L i W ∧ W.card ≤ 8) ∧ x ∈ W) fun W hW => by
        obtain ⟨_, ⟨h2, h3⟩, h4⟩ := mem_filter.1 hW
        exact ⟨h2.1, h3, h2.2, h4⟩
    exact Nat.cast_le.2 (h1.trans (two_pow_le_Dg L))
  intro i
  induction i with
  | zero =>
    intro A _ x
    simp only [kb, mul_zero, sum_const_zero]; exact hs.a_nonneg
  | succ i ih =>
    intro A hA x
    set k := kb L κ₀ C p ρ i with hk
    have hkl : ∀ y ∈ kids L A, y.lev = i := fun y hy => by
      have := hA _ ((mem_kids hodd hA).1 hy); simpa [up] using this
    -- 旧活动度经取闭包后的和
    have hMx : ∀ x, Mx (up (L := L)) (kids L A) ∅ C (fun _ => M) k x ≤
        Dg L * (Dg L * ((Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀)) + 1 / 4 * a := by
      intro x
      have hterm : ∀ X ∈ (polys (kids L A)).filter (fun X => x ∈ X.image (up (L := L))),
          gw (γe ∅ (fun _ => M) 4) (X.image (up (L := L))) * (C ^ (X \ ∅).card * k X) ≤
            (if IsPoly L i X ∧ X.card ≤ 8 then (Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀ else 0) +
              (Real.exp 4 * C) ^ 9 / M * (M ^ X.card * k X) := by
        intro X hX
        have h1 : gw (γe ∅ (fun _ => M) 4) (X.image (up (L := L))) =
            (Real.exp 4 * M) ^ (X.image (up (L := L))).card := by
          refine gw_const fun y _ => ?_
          rw [γe, if_neg (notMem_empty _), mul_comm]
        have hpos : 0 ≤ (Real.exp 4 * C) ^ 9 / M * (M ^ X.card * k X) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (hkn i X))
        rw [h1, sdiff_empty]
        by_cases hP : IsPoly L i X
        swap
        · rw [hk, kb_zero hP]; simp [hP]
        by_cases h8 : X.card ≤ 8
        · rw [if_pos ⟨hP, h8⟩]
          refine le_add_of_le_of_nonneg ?_ hpos
          rw [← mul_assoc]
          refine mul_le_mul (mul_le_mul ?_ (pow_le_pow_right₀ hs.C_ge h8) (by positivity)
            (by positivity)) (kb_small hs.κ_nonneg h8) (hkn i X) (by positivity)
          exact pow_le_pow_right₀ (by nlinarith) (card_image_le.trans h8)
        · rw [if_neg fun h => h8 h.2, zero_add, ← mul_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hkn i X)
          have h2 := weight_bulk hodd hL hs.C_ge hMB hP (by omega)
          rw [div_mul_eq_mul_div, le_div_iff₀ hM0]
          linarith
      calc Mx (up (L := L)) (kids L A) ∅ C (fun _ => M) k x
          ≤ ∑ X ∈ (polys (kids L A)).filter (fun X => x ∈ X.image (up (L := L))),
            ((if IsPoly L i X ∧ X.card ≤ 8 then (Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀ else 0) +
              (Real.exp 4 * C) ^ 9 / M * (M ^ X.card * k X)) := sum_le_sum hterm
        _ ≤ ∑ y ∈ (kids L A).filter (fun y => up (L := L) y = x),
            ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X),
              ((if IsPoly L i X ∧ X.card ≤ 8 then (Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀ else 0) +
                (Real.exp 4 * C) ^ 9 / M * (M ^ X.card * k X)) := by
            have hg0 : ∀ X, 0 ≤ (if IsPoly L i X ∧ X.card ≤ 8 then
                (Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀ else 0) +
                (Real.exp 4 * C) ^ 9 / M * (M ^ X.card * k X) := fun X => by
              have h1 := hkn i X
              have h2 := hs.κ_nonneg
              refine add_nonneg ?_ (mul_nonneg (by positivity) (mul_nonneg (by positivity) h1))
              split_ifs <;> positivity
            exact sum_image_le _ _ hg0 x
        _ ≤ ∑ y ∈ (kids L A).filter (fun y => up (L := L) y = x),
            (Dg L * ((Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀) + (Real.exp 4 * C) ^ 9 / M * a) := by
            refine sum_le_sum fun y _ => ?_
            rw [sum_add_distrib, ← mul_sum]
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ih _ hkl y) (by positivity))
            rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
            refine mul_le_mul_of_nonneg_right (le_trans ?_ (hcount i (kids L A).powerset y))
              (by have := hs.κ_nonneg; positivity)
            refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
            obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
            exact mem_filter.2 ⟨h1, h3, h2⟩
        _ ≤ Dg L * (Dg L * ((Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀) + (Real.exp 4 * C) ^ 9 / M * a) := by
            rw [sum_const, nsmul_eq_mul]
            have h1 := hs.κ_nonneg
            have h2 := hs.a_nonneg
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            by_cases hx : x ∈ A
            · exact (geomB hodd hL hA).fib x (by rw [image_kids hodd hA]; exact hx)
            · rw [filter_false_of_mem]
              · rw [card_empty, Nat.cast_zero]; exact Nat.cast_nonneg _
              · intro y hy h3
                exact hx (h3 ▸ (mem_kids hodd hA).1 hy)
        _ ≤ _ := by
            rw [mul_add]
            refine add_le_add le_rfl ?_
            rw [← mul_assoc, mul_div_assoc']
            refine mul_le_mul_of_nonneg_right ?_ hs.a_nonneg
            rw [div_le_iff₀ hM0]; linarith [hs.M_ge]
    -- 一步的数值界
    have hsum : Dg L * M ^ 8 * κ₀ ≤ 3 / 4 * a ∧
        Dg L * (Dg L * ((Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀)) + 1 / 4 * a + Ex (Dg L) C p ρ M ≤
          a - Dg L * M ^ 8 * κ₀ := by
      have h1 := hs.small
      have h2 := hs.κ_nonneg
      have h3 : 0 ≤ Dg L * (Dg L * ((Real.exp 4 * M) ^ 8 * C ^ 8 * κ₀)) := by positivity
      constructor <;> linarith
    have hstep := num_step (geomB hodd hL hA) hD1 (Sm := SmA L A)
      (fun W hW => by rw [image_kids hodd hA]; exact (mem_SmA.1 hW).1)
      (fun W hW => (mem_SmA.1 hW).2.2) (card_SmA_le hodd.pos hA) (γ := fun _ => M)
      (fun _ => hM1) hM1 (fun _ _ => le_rfl) hC0 hs.p_nonneg hs.ρ_nonneg (hkn i) (μ := a) hs.Da
      (fun y _ => by
        have h1 := hMx y
        have h2 := hsum.2
        have h3 : 0 ≤ Dg L * M ^ 8 * κ₀ := by have := hs.κ_nonneg; positivity
        linarith) hs.a_nonneg x
    rw [image_kids hodd hA] at hstep
    have hkN : ∀ Z, 0 ≤ kNew (Tch L) (up (L := L)) (kids L A) ∅ (kids L A) (SmA L A) C p ρ k Z :=
      fun Z => kNew_nonneg hC0 hs.p_nonneg hs.ρ_nonneg (hkn i) Z
    calc _ ≤ ∑ Z ∈ A.powerset.filter (fun Z => x ∈ Z),
          ((if IsPoly L (i + 1) Z ∧ Z.card ≤ 8 then M ^ 8 * κ₀ else 0) + gw (fun _ => M) Z *
            kNew (Tch L) (up (L := L)) (kids L A) ∅ (kids L A) (SmA L A) C p ρ k Z) := by
          refine sum_le_sum fun Z hZ => ?_
          have hZA : Z ⊆ A := mem_powerset.1 (mem_filter.1 hZ).1
          have h1 : gw (fun _ => M) Z = M ^ Z.card := gw_const fun _ _ => rfl
          have h2 : 0 ≤ M ^ Z.card *
              kNew (Tch L) (up (L := L)) (kids L A) ∅ (kids L A) (SmA L A) C p ρ k Z :=
            mul_nonneg (by positivity) (hkN Z)
          rw [h1]
          by_cases hP : IsPoly L (i + 1) Z
          swap
          · rw [kb_zero hP, mul_zero, if_neg fun h => hP h.1, zero_add]; exact h2
          by_cases h8 : Z.card ≤ 8
          · rw [if_pos ⟨hP, h8⟩]
            refine le_add_of_le_of_nonneg ?_ h2
            exact mul_le_mul (pow_le_pow_right₀ hM1 h8) (kb_small hs.κ_nonneg h8)
              (hkn (i + 1) Z) (by positivity)
          · rw [if_neg fun h => h8 h.2, zero_add, kb, if_pos hP, if_neg h8, kNew_nb hodd hA hZA]
      _ ≤ Dg L * (M ^ 8 * κ₀) + (Mx (up (L := L)) (kids L A) ∅ C (fun _ => M) k x +
            if x ∈ A then Ex (Dg L) C p ρ M else 0) := by
          rw [sum_add_distrib]
          refine add_le_add ?_ hstep
          rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (hcount (i + 1) A.powerset x))
            (by have := hs.κ_nonneg; positivity)
          refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
          obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
          exact mem_filter.2 ⟨h1, h3, h2⟩
      _ ≤ a := by
          have h1 := hMx x
          have h2 := hsum.2
          have h3 : (if x ∈ A then Ex (Dg L) C p ρ M else 0) ≤ Ex (Dg L) C p ρ M := by
            split_ifs; exacts [le_rfl, hEx]
          linarith

end

end Tiling

end ConformalPhi4
