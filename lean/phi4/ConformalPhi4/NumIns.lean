/-
局部插入的归纳估计，数值部分（引理 15.7）。

`InsN i ω n`：插入在第 `i` 层的数值界 `ω`，`∑_{X ∋ y} 𝖠_i(X) ω(X) ≤ n`，`y` 是锚块。
* `mass_one`：单个聚合物取闭包后的权。含于 `Ω_{i+1}` 的小集乘常数 `(e⁴C)^8`，其余乘 `θ = (e⁴C)^217/M₁`；
* `ins_num`：一步之后的加权和，体的活动度与小量都可以放大 `c` 倍（余项的估计要用 `c = 1 + τ`）；
* `ins_num_fz`：锚块不再合并时（`y ∉ Ω_{i+1}`），加权和不增。
-/
import ConformalPhi4.InsPair
import ConformalPhi4.NumI2

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Tiling

open Step ConformalPhi4.Lattice Cluster Extraction ActBound

open Classical in
section

variable {L : ℕ} {Om : ℕ → Finset (Fin 3 → ℤ)} {κ₀ C p ρ M₁ M a β : ℝ} {i : ℕ}

attribute [local irreducible] Dg

/-- 权的收缩因子。 -/
noncomputable def θw (C M₁ : ℝ) : ℝ := (Real.exp 4 * C) ^ 217 / M₁

lemma one_le_B (hC : 1 ≤ C) : 1 ≤ Real.exp 4 * C := by
  have : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  nlinarith

lemma SmallI2.C_ge (hs : SmallI2 L κ₀ C p ρ M₁ M a β) : 1 ≤ C := hs.s156.C_ge

lemma SmallI2.MB (hs : SmallI2 L κ₀ C p ρ M₁ M a β) : (Real.exp 4 * C) ^ 217 ≤ M₁ := by
  have h1 : 1 ≤ (Real.exp 4 * C) ^ 217 := one_le_pow₀ (one_le_B hs.C_ge)
  have h2 := one_le_Dg (L := L)
  refine le_trans ?_ hs.M₁_ge
  exact le_mul_of_one_le_left (by linarith) (by linarith)

lemma SmallI2.M1 (hs : SmallI2 L κ₀ C p ρ M₁ M a β) : 1 ≤ M₁ :=
  (one_le_pow₀ (one_le_B hs.C_ge)).trans hs.MB

lemma θw_nonneg (hC : 1 ≤ C) (hM : 1 ≤ M₁) : 0 ≤ θw C M₁ := by
  have := one_le_B hC; unfold θw; positivity

lemma SmallI2.θw_le (hs : SmallI2 L κ₀ C p ρ M₁ M a β) : θw C M₁ ≤ 1 := by
  rw [θw, div_le_one (by linarith [hs.M1])]; exact hs.MB

/-- 单个活动度取闭包后的权。 -/
theorem mass_one (h : Levels L Om) (hC : 1 ≤ C) (hM : (Real.exp 4 * C) ^ 217 ≤ M₁) (i : ℕ)
    {X : Finset Blk} (hX : X ⊆ tl L Om i) (hc : Conn (Tch L) X) (hne : (X \ fz L Om i).Nonempty) :
    gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) * C ^ (X \ fz L Om i).card ≤
      (if X ⊆ mg L Om i ∧ X.card ≤ 8 then (Real.exp 4 * C) ^ 8 else θw C M₁) *
        gw (γl Om M₁ i) X := by
  have hB1 := one_le_B hC
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hM1 : 1 ≤ M₁ := (one_le_pow₀ hB1).trans hM
  have hM0 : 0 < M₁ := by linarith
  by_cases hmg : X ⊆ mg L Om i
  · have hF : X \ fz L Om i = X := sdiff_eq_self_iff_disjoint.2
      (disjoint_left.2 fun x hx hf => fz_act hf (mg_act (hmg hx)))
    have h2 : gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) =
        (Real.exp 4 * M₁ ^ 2) ^ (X.image (cls L Om i)).card := by
      refine gw_const fun y hy => ?_
      have h3 : y ∈ act Om (i + 1) := by
        rw [← image_mg h i]; exact image_subset_image hmg hy
      rw [γe, if_neg fun h4 => fz_act_succ h4 h3, γl, if_pos h3, mul_comm]
    have h3 : gw (γl Om M₁ i) X = (M₁ ^ 2) ^ X.card :=
      gw_const fun y hy => by rw [γl, if_pos (mg_act (hmg hy))]
    have h4 : 1 ≤ Real.exp 4 * M₁ ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hM1]
    rw [hF, h2, h3]
    by_cases h8 : X.card ≤ 8
    · rw [if_pos ⟨hmg, h8⟩]
      calc (Real.exp 4 * M₁ ^ 2) ^ (X.image (cls L Om i)).card * C ^ X.card
          ≤ (Real.exp 4 * M₁ ^ 2) ^ X.card * C ^ X.card :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h4 card_image_le) (by positivity)
        _ = (Real.exp 4 * C) ^ X.card * (M₁ ^ 2) ^ X.card := by rw [mul_pow, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 h8) (by positivity)
    · rw [if_neg fun h5 => h8 h5.2]
      have h5 : X.image (cls L Om i) = X.image (up (L := L)) :=
        image_congr fun x hx => cls_mg (hmg hx)
      have h9 : (Real.exp 4 * C) ^ 9 ≤ M₁ ^ 2 := by
        calc (Real.exp 4 * C) ^ 9 ≤ (Real.exp 4 * C) ^ 217 := pow_le_pow_right₀ hB1 (by norm_num)
          _ ≤ M₁ := hM
          _ ≤ M₁ ^ 2 := le_self_pow₀ hM1 (by norm_num)
      have h6 := weight_bulk h.odd h.large hC h9 (i := i) (X := X)
        ⟨hc, fun x hx => (mem_mg.1 (hmg hx)).1⟩ (by omega)
      rw [h5, θw, div_mul_eq_mul_div, le_div_iff₀ hM0]
      have h7 : 0 ≤ (Real.exp 4 * M₁ ^ 2) ^ (X.image (up (L := L))).card * C ^ X.card := by positivity
      calc _ = M₁ * ((Real.exp 4 * M₁ ^ 2) ^ (X.image (up (L := L))).card * C ^ X.card) := by ring
        _ ≤ M₁ ^ 2 * ((Real.exp 4 * M₁ ^ 2) ^ (X.image (up (L := L))).card * C ^ X.card) :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 (by norm_num)) h7
        _ ≤ (Real.exp 4 * C) ^ 9 * (M₁ ^ 2) ^ X.card := h6
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by norm_num)) (by positivity)
  · rw [if_neg fun h5 => hmg h5.1, θw, div_mul_eq_mul_div, le_div_iff₀ hM0]
    have := weight_gain h i hX hc hmg hC hM hne
    linarith

/-- 冻结的聚合物不变。 -/
lemma mass_fz (i : ℕ) {X : Finset Blk} (hX : X ⊆ fz L Om i) (hXt : X ⊆ tl L Om i) :
    gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) * C ^ (X \ fz L Om i).card =
      gw (γl Om M₁ i) X := by
  have h1 : X.image (cls L Om i) = X := by
    conv_rhs => rw [← image_id (s := X)]
    exact image_congr fun x hx => cls_not_mg (hXt hx) fun h2 => fz_act (hX hx) (mg_act h2)
  rw [h1, sdiff_eq_empty_iff_subset.2 hX, card_empty, pow_zero, mul_one]
  refine prod_congr rfl fun x hx => ?_
  rw [γe, if_pos (hX hx), γl, γl, if_neg (fz_act (hX hx)), if_neg (fz_act_succ (hX hx))]

/-- 插入的数值界。 -/
structure InsN (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (M₁ : ℝ) (i : ℕ) (y : Blk)
    (ω : Finset Blk → ℝ) (n : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ ω X
  conn : ∀ X, ¬ Conn (Tch L) X → ω X = 0
  lev0 : ∀ X, ∀ x ∈ X, x.lev = 0 → x ∉ mg L Om i → ω X = 0
  sum : ∑ X ∈ (tl L Om i).powerset.filter (fun X => y ∈ X), gw (γl Om M₁ i) X * ω X ≤ n

/-- 插入取闭包后的加权和。 -/
noncomputable def massY (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (C M₁ : ℝ) (i : ℕ) (y : Blk)
    (ω : Finset Blk → ℝ) : ℝ :=
  ∑ X ∈ (polys (tl L Om i)).filter (fun X => y ∈ X),
    gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
      (C ^ (X \ fz L Om i).card * ω X)

lemma polys_filter (Λ : Finset Blk) (y : Blk) :
    (polys Λ).filter (fun X => y ∈ X) = Λ.powerset.filter fun X => y ∈ X := by
  ext X
  simp only [mem_filter, mem_polys, mem_powerset]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨y, h.2⟩⟩, h.2⟩⟩

lemma massY_nonneg (hC : 0 ≤ C) (hM : 1 ≤ M₁) {y : Blk} {ω : Finset Blk → ℝ} (hω : ∀ X, 0 ≤ ω X) :
    0 ≤ massY L Om C M₁ i y ω := sum_nonneg fun X _ =>
  mul_nonneg (gw_nonneg (one_le_γe (one_le_γl hM _) (by norm_num)) _)
    (mul_nonneg (pow_nonneg hC _) (hω X))

/-- 一般的一步：乘常数 `(e⁴C)^8`。 -/
lemma massY_le (h : Levels L Om) (hC : 1 ≤ C) (hM : (Real.exp 4 * C) ^ 217 ≤ M₁) {y : Blk}
    (hy : y ∈ act Om i) {ω : Finset Blk → ℝ} {n : ℝ} (hω : InsN L Om M₁ i y ω n) :
    massY L Om C M₁ i y ω ≤ (Real.exp 4 * C) ^ 8 * n := by
  have hB1 := one_le_B hC
  have hM1 : 1 ≤ M₁ := (one_le_pow₀ hB1).trans hM
  have hθ : θw C M₁ ≤ (Real.exp 4 * C) ^ 8 := by
    refine le_trans ?_ (one_le_pow₀ hB1)
    rw [θw, div_le_one (by linarith)]; exact hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hω.sum (by positivity))
  rw [massY, polys_filter, mul_sum]
  refine sum_le_sum fun X hX => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  by_cases hc : Conn (Tch L) X
  swap
  · rw [hω.conn X hc]; simp
  have h3 := mass_one h hC hM i (mem_powerset.1 h1) hc
    ⟨y, mem_sdiff.2 ⟨h2, fun h4 => fz_act h4 hy⟩⟩
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (hω.nonneg X)
  refine mul_le_mul_of_nonneg_right ?_ (gw_nonneg (one_le_γl hM1 i) X)
  split_ifs
  · exact le_rfl
  · exact hθ

/-- 锚块不合并时，加权和不增。 -/
lemma massY_le_fz (h : Levels L Om) (hC : 1 ≤ C) (hM : (Real.exp 4 * C) ^ 217 ≤ M₁) {y : Blk}
    (hy : y ∉ mg L Om i) {ω : Finset Blk → ℝ} {n : ℝ} (hω : InsN L Om M₁ i y ω n) :
    massY L Om C M₁ i y ω ≤ n := by
  have hB1 := one_le_B hC
  have hM1 : 1 ≤ M₁ := (one_le_pow₀ hB1).trans hM
  refine le_trans ?_ hω.sum
  rw [massY, polys_filter]
  refine sum_le_sum fun X hX => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  rw [← mul_assoc]
  by_cases hF : X ⊆ fz L Om i
  · rw [mass_fz i hF (mem_powerset.1 h1)]
  by_cases hc : Conn (Tch L) X
  swap
  · rw [hω.conn X hc]; simp
  have h3 := mass_one h hC hM i (mem_powerset.1 h1) hc (by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]; exact hF)
  rw [if_neg fun h5 => hy (h5.1 h2)] at h3
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (hω.nonneg X)
  refine mul_le_of_le_one_left (gw_nonneg (one_le_γl hM1 i) X) ?_
  rw [θw, div_le_one (by linarith)]; exact hM

/-- 体与边界的活动度：`ks_sum0` 证明中的估计。 -/
lemma Mx_ks (h : Levels L Om) (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (hβ : 0 ≤ β) (i : ℕ) {x : Blk}
    (hx : x ∈ tl L Om (i + 1)) (hxf : x ∉ fz L Om i) :
    Mx (cls L Om i) (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) (ks L Om κ₀ C p ρ i) x ≤
      Dg L * a + 1 / 8 * β := by
  have hD1 := one_le_Dg (L := L)
  have hs' := hs.s156
  have hC0 : 0 ≤ C := zero_le_one.trans hs'.C_ge
  have hB1 := one_le_B hs'.C_ge
  have hM1 := hs.M1
  have hM0 : 0 < M₁ := by linarith
  have ha0 := hs'.a_nonneg
  have hkn := ks_nonneg (L := L) (Om := Om) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg i
  have hkb := kb_nonneg (L := L) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg
  have hγ : ∀ i x, 1 ≤ γl Om M₁ i x := one_le_γl hM1
  have hθ0 : 0 ≤ θw C M₁ := θw_nonneg hs'.C_ge hM1
  have hDθ : Dg L * θw C M₁ ≤ 1 / 8 := by
    rw [θw, mul_div_assoc', div_le_iff₀ hM0]; linarith [hs.M₁_ge]
  have hθ8 : θw C M₁ ≤ 1 / 8 := le_trans (le_mul_of_one_le_left hθ0 hD1) hDθ
  set k := ks L Om κ₀ C p ρ i with hk
  have hterm : ∀ X ∈ polys (tl L Om i), (X \ fz L Om i).Nonempty →
      gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
        (C ^ (X \ fz L Om i).card * k X) ≤
        (if X ⊆ mg L Om i then M ^ X.card * kb L κ₀ C p ρ i X else 0) +
          θw C M₁ * (gw (γl Om M₁ i) X * k X) := by
    intro X hX hne
    have hXt := (mem_polys.1 hX).1
    have hpos : 0 ≤ θw C M₁ * (gw (γl Om M₁ i) X * k X) :=
      mul_nonneg hθ0 (mul_nonneg (gw_nonneg (hγ i) X) (hkn X))
    by_cases hc : Conn (Tch L) X
    swap
    · have : k X = 0 := ks_zero hc
      rw [this]; simp only [mul_zero, add_zero]
      split_ifs
      · exact mul_nonneg (pow_nonneg (le_trans (by positivity) hs.M_ge) _) (hkb i X)
      · exact le_rfl
    by_cases hmg : X ⊆ mg L Om i
    · rw [if_pos hmg]
      refine le_add_of_le_of_nonneg ?_ hpos
      have h1 : k X = kb L κ₀ C p ρ i X := ks_bk hc (bk_mg h hmg)
      rw [h1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hkb i X)
      have h2 : gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) =
          (Real.exp 4 * M₁ ^ 2) ^ (X.image (cls L Om i)).card := by
        refine gw_const fun y hy => ?_
        have h3 : y ∈ act Om (i + 1) := by
          rw [← image_mg h i]; exact image_subset_image hmg hy
        rw [γe, if_neg fun h4 => fz_act_succ h4 h3, γl, if_pos h3, mul_comm]
      have h4 : 1 ≤ Real.exp 4 * M₁ ^ 2 := by
        have : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
        nlinarith [one_le_pow₀ (n := 2) hM1]
      rw [h2]
      calc (Real.exp 4 * M₁ ^ 2) ^ (X.image (cls L Om i)).card * C ^ (X \ fz L Om i).card
          ≤ (Real.exp 4 * M₁ ^ 2) ^ X.card * C ^ X.card :=
            mul_le_mul (pow_le_pow_right₀ h4 card_image_le)
              (pow_le_pow_right₀ hs'.C_ge (card_le_card sdiff_subset)) (by positivity)
              (by positivity)
        _ = (Real.exp 4 * C * M₁ ^ 2) ^ X.card := by rw [← mul_pow]; ring
        _ ≤ M ^ X.card := pow_le_pow_left₀ (by positivity) hs.M_ge _
    · rw [if_neg hmg, zero_add]
      have h1 := mass_one h hs'.C_ge hs.MB i hXt hc hne
      rw [if_neg fun h5 => hmg h5.1] at h1
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (hkn X)
  have hsumk : ∀ y, ∑ X ∈ (tl L Om i).powerset.filter (fun X => y ∈ X),
      ((if X ⊆ mg L Om i then M ^ X.card * kb L κ₀ C p ρ i X else 0) +
        θw C M₁ * (gw (γl Om M₁ i) X * k X)) ≤ a + θw C M₁ * β := by
    intro y
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ks_sum h hs hβ i y) hθ0)
    rw [← sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
      fun X _ _ => mul_nonneg (pow_nonneg (le_trans (by positivity) hs.M_ge) _) (hkb i X))
      (kb_sum h.odd h.large hs' i (mg L Om i) (fun l hl => (mem_mg.1 hl).1) y)
    obtain ⟨h1, h2⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨mem_powerset.2 h2, (mem_filter.1 h1).2⟩
  have hnn : ∀ X, 0 ≤ gw (γl Om M₁ i) X * k X := fun X => mul_nonneg (gw_nonneg (hγ i) X) (hkn X)
  by_cases hxa : x ∈ act Om (i + 1)
  · have hpre : ∀ y ∈ tl L Om i, cls L Om i y = x → y ∈ mg L Om i := by
      intro y hy hyx
      by_contra hn
      rw [cls_not_mg hy hn] at hyx
      subst hyx
      rcases mem_tl.1 hy with h1 | h1
      · exact fz_act_succ h1 hxa
      · exact act_succ h1 hxa
    have h1 : Mx (cls L Om i) (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) k x ≤
        Dg L * (a + θw C M₁ * β) := by
      refine le_trans (sum_le_sum fun X hX => ?_) (sum_image_le' (fun X => ?_) ?_ hsumk
        (add_nonneg ha0 (mul_nonneg hθ0 hβ)))
      · obtain ⟨h1, h2⟩ := mem_filter.1 hX
        refine hterm X h1 ?_
        obtain ⟨y, hy, hyx⟩ := mem_image.1 h2
        have h3 := hpre y ((mem_polys.1 h1).1 hy) hyx
        exact ⟨y, mem_sdiff.2 ⟨hy, fun h4 => fz_act h4 (mg_act h3)⟩⟩
      · refine add_nonneg ?_ (mul_nonneg hθ0 (hnn X))
        split_ifs
        · exact mul_nonneg (pow_nonneg (le_trans (by positivity) hs.M_ge) _) (hkb i X)
        · exact le_rfl
      · have h1 : (tl L Om i).filter (fun y => cls L Om i y = x) =
            (mg L Om i).filter fun y => cls L Om i y = x := by
          ext y
          simp only [mem_filter]
          exact ⟨fun h2 => ⟨hpre y h2.1 h2.2, h2.2⟩,
            fun h2 => ⟨mem_tl.2 (Or.inr (mg_act h2.1)), h2.2⟩⟩
        rw [h1]
        exact (geom h i).fib x (by rw [image_mg h i]; exact hxa)
    refine h1.trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hDθ hβ)
  · have hself : ∀ X ∈ polys (tl L Om i), x ∈ X.image (cls L Om i) → x ∈ X ∧ x ∉ mg L Om i := by
      intro X hX hxX
      obtain ⟨y, hy, hyx⟩ := mem_image.1 hxX
      have h1 : y ∉ mg L Om i := fun h2 => hxa (by
        rw [← image_mg h i, ← hyx]; exact mem_image_of_mem _ h2)
      rw [cls_not_mg ((mem_polys.1 hX).1 hy) h1] at hyx
      exact hyx ▸ ⟨hy, h1⟩
    refine le_trans (sum_le_sum fun X hX => ?_) (?_ : ∑ X ∈ (polys (tl L Om i)).filter
      (fun X => x ∈ X.image (cls L Om i)), θw C M₁ * (gw (γl Om M₁ i) X * k X) ≤ _)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hX
      obtain ⟨h3, h4⟩ := hself X h1 h2
      have h5 := hterm X h1 ⟨x, mem_sdiff.2 ⟨h3, hxf⟩⟩
      rwa [if_neg fun h6 => h4 (h6 h3), zero_add] at h5
    · rw [← mul_sum]
      have h6 : ∑ X ∈ (polys (tl L Om i)).filter (fun X => x ∈ X.image (cls L Om i)),
          gw (γl Om M₁ i) X * k X ≤ β := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => hnn X)
          (ks_sum h hs hβ i x)
        obtain ⟨h1, h2⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h1).1, (hself X h1 h2).1⟩
      have h7 : 0 ≤ Dg L * a := by positivity
      calc _ ≤ 1 / 8 * β := mul_le_mul hθ8 h6 (sum_nonneg fun X _ => hnn X) (by norm_num)
        _ ≤ _ := by linarith

/-- 含锚块的聚合物上是插入 `ω`，其余是放大 `c` 倍的 `ks`。 -/
noncomputable def kI (y : Blk) (c : ℝ) (ω k : Finset Blk → ℝ) (X : Finset Blk) : ℝ :=
  if y ∈ X then ω X else c * k X

lemma kI_nonneg {y : Blk} {c : ℝ} (hc : 0 ≤ c) {ω k : Finset Blk → ℝ} (hω : ∀ X, 0 ≤ ω X)
    (hk : ∀ X, 0 ≤ k X) (X : Finset Blk) : 0 ≤ kI y c ω k X := by
  unfold kI; split_ifs; exacts [hω X, mul_nonneg hc (hk X)]

lemma Ex_mul (D C p ρ Γ c : ℝ) : Ex D C (c * p) (c * ρ) Γ = c * Ex D C p ρ Γ := by unfold Ex; ring

/-- `Mx` 的分解。 -/
lemma Mx_kI (hC : 0 ≤ C) (hM : 1 ≤ M₁) {y : Blk} {c : ℝ} (hc : 0 ≤ c) {ω k : Finset Blk → ℝ}
    (hω : ∀ X, 0 ≤ ω X) (hk : ∀ X, 0 ≤ k X) (x : Blk) :
    Mx (cls L Om i) (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) (kI y c ω k) x ≤
      c * Mx (cls L Om i) (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) k x +
        massY L Om C M₁ i y ω := by
  have hg : ∀ X : Finset Blk, 0 ≤ gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) :=
    fun X => gw_nonneg (one_le_γe (one_le_γl hM _) (by norm_num)) _
  have h1 : ∀ X, gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
      (C ^ (X \ fz L Om i).card * kI y c ω k X) ≤
      c * (gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
        (C ^ (X \ fz L Om i).card * k X)) +
      if y ∈ X then gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
        (C ^ (X \ fz L Om i).card * ω X) else 0 := by
    intro X
    unfold kI
    have h2 : 0 ≤ c * (gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
        (C ^ (X \ fz L Om i).card * k X)) :=
      mul_nonneg hc (mul_nonneg (hg X) (mul_nonneg (pow_nonneg hC _) (hk X)))
    split_ifs
    · linarith
    · rw [add_zero]; exact le_of_eq (by ring)
  refine (sum_le_sum fun X _ => h1 X).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add le_rfl ?_
  rw [← sum_filter, massY]
  refine sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ =>
    mul_nonneg (hg X) (mul_nonneg (pow_nonneg hC _) (hω X))
  obtain ⟨h2, h3⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨(mem_filter.1 h2).1, h3⟩

/-- 一步之后的数值界。 -/
noncomputable def kI' (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (κ₀ C p ρ : ℝ) (i : ℕ) (y : Blk) (c : ℝ)
    (ω : Finset Blk → ℝ) (Z : Finset Blk) : ℝ :=
  kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i) (SmA L (act Om (i + 1))) C (c * p)
    (c * ρ) (kI y c ω (ks L Om κ₀ C p ρ i)) Z

/-- **一步的加权和**。 -/
theorem ins_num (h : Levels L Om) (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (hβ : 0 ≤ β) (i : ℕ) {y : Blk}
    {ω : Finset Blk → ℝ} {n : ℝ} (hω : InsN L Om M₁ i y ω n) {c m₀ : ℝ} (hc : 1 ≤ c)
    (hm : massY L Om C M₁ i y ω ≤ m₀) (hD : Dg L * (c * β + m₀) ≤ 1) (x : Blk) :
    ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => x ∈ Z),
      gw (γl Om M₁ (i + 1)) Z * kI' L Om κ₀ C p ρ i y c ω Z ≤
      Mx (cls L Om i) (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) (kI y c ω (ks L Om κ₀ C p ρ i)) x +
        if x ∈ act Om (i + 1) then c * Ex (Dg L) C p ρ (M₁ ^ 2) else 0 := by
  have hD1 := one_le_Dg (L := L)
  have hs' := hs.s156
  have hc0 : 0 ≤ c := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hs'.C_ge
  have hM1 := hs.M1
  have hkn := ks_nonneg (L := L) (Om := Om) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg i
  have hm0 : 0 ≤ m₀ := (massY_nonneg hC0 hM1 hω.nonneg).trans hm
  have hEx : 0 ≤ Ex (Dg L) C p ρ (M₁ ^ 2) := by
    unfold Ex; have := hs'.p_nonneg; have := hs'.ρ_nonneg; positivity
  have hstep := num_step (geom h i) hD1 (Sm := SmA L (act Om (i + 1)))
    (fun W hW => by rw [image_mg h i]; exact (mem_SmA.1 hW).1)
    (fun W hW => (mem_SmA.1 hW).2.2) (card_SmA_le h.odd.pos fun l hl => (mem_act.1 hl).1)
    (γ := γl Om M₁ (i + 1)) (one_le_γl hM1 (i + 1)) (Γ := M₁ ^ 2) (one_le_pow₀ hM1)
    (fun x hx => by rw [image_mg h i] at hx; rw [γl, if_pos hx]) hC0 (p := c * p) (ρ := c * ρ)
    (mul_nonneg hc0 hs'.p_nonneg) (mul_nonneg hc0 hs'.ρ_nonneg)
    (k := kI y c ω (ks L Om κ₀ C p ρ i)) (kI_nonneg hc0 hω.nonneg hkn) (μ := c * β + m₀) hD
    (fun x hx => by
      rw [image_tl h i, Finset.mem_sdiff] at hx
      have h1 := Mx_kI (i := i) (L := L) (Om := Om) hC0 hM1 (y := y) hc0 hω.nonneg hkn x
      have h2 := Mx_ks h hs hβ i hx.1 hx.2
      have h3 := mul_le_mul_of_nonneg_left h2 hc0
      have h4 := hs.small
      have h5 := hs'.a_nonneg
      rw [Ex_mul]
      have h6 : c * (a + Dg L * a + Ex (Dg L) C p ρ (M₁ ^ 2)) ≤ c * (β / 2) :=
        mul_le_mul_of_nonneg_left h4 hc0
      nlinarith [mul_nonneg hc0 h5, mul_nonneg hc0 hβ]) (by positivity) x
  rw [image_tl h i, image_mg h i, Ex_mul] at hstep
  exact hstep

/-- 锚块要合并时。 -/
theorem ins_num_act (h : Levels L Om) (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (hβ : 0 ≤ β) (i : ℕ)
    {y : Blk} {ω : Finset Blk → ℝ} {n : ℝ} (hω : InsN L Om M₁ i y ω n) {c m₀ : ℝ} (hc : 1 ≤ c)
    (hm : massY L Om C M₁ i y ω ≤ m₀) (hD : Dg L * (c * β + m₀) ≤ 1) {x : Blk}
    (hx : x ∈ act Om (i + 1)) :
    ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => x ∈ Z),
      gw (γl Om M₁ (i + 1)) Z * kI' L Om κ₀ C p ρ i y c ω Z ≤ c * β + m₀ := by
  have hs' := hs.s156
  have hc0 : 0 ≤ c := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hs'.C_ge
  have hkn := ks_nonneg (L := L) (Om := Om) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg i
  have h0 := ins_num h hs hβ i hω hc hm hD x
  rw [if_pos hx] at h0
  have h1 := Mx_kI (i := i) (L := L) (Om := Om) hC0 hs.M1 (y := y) hc0 hω.nonneg hkn x
  have h2 := Mx_ks h hs hβ i (mem_tl.2 (Or.inr hx)) fun h3 => fz_act_succ h3 hx
  have h3 := mul_le_mul_of_nonneg_left h2 hc0
  have h5 := hs'.a_nonneg
  have h6 : c * (a + Dg L * a + Ex (Dg L) C p ρ (M₁ ^ 2)) ≤ c * (β / 2) :=
    mul_le_mul_of_nonneg_left hs.small hc0
  nlinarith [mul_nonneg hc0 h5, mul_nonneg hc0 hβ]

lemma self_of_not_act (h : Levels L Om) (i : ℕ) {x : Blk} (hxa : x ∉ act Om (i + 1))
    {X : Finset Blk} (hX : X ⊆ tl L Om i) (hxX : x ∈ X.image (cls L Om i)) :
    x ∈ X ∧ x ∉ mg L Om i := by
  obtain ⟨y, hy, hyx⟩ := mem_image.1 hxX
  have h1 : y ∉ mg L Om i := fun h2 => hxa (by
    rw [← image_mg h i, ← hyx]; exact mem_image_of_mem _ h2)
  rw [cls_not_mg (hX hy) h1] at hyx
  exact hyx ▸ ⟨hy, h1⟩

/-- **锚块不合并时，加权和不增。** -/
theorem ins_num_fz (h : Levels L Om) (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (hβ : 0 ≤ β) (i : ℕ)
    {y : Blk} (hyt : y ∈ tl L Om i) (hy : y ∉ mg L Om i) {ω : Finset Blk → ℝ} {n : ℝ}
    (hω : InsN L Om M₁ i y ω n) (hD : Dg L * (1 * β + n) ≤ 1) :
    ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => y ∈ Z),
      gw (γl Om M₁ (i + 1)) Z * kI' L Om κ₀ C p ρ i y 1 ω Z ≤ n := by
  have hm := massY_le_fz h hs.C_ge hs.MB hy hω
  have hC0 : 0 ≤ C := zero_le_one.trans hs.C_ge
  have hya : y ∉ act Om (i + 1) := by
    rcases mem_tl.1 hyt with h1 | h1
    · exact fz_act_succ h1
    · exact act_succ h1
  have h0 := ins_num h hs hβ i hω le_rfl hm hD y
  rw [if_neg hya, add_zero] at h0
  refine h0.trans (le_trans (le_of_eq ?_) hm)
  rw [Mx, massY]
  have h1 : (polys (tl L Om i)).filter (fun X => y ∈ X.image (cls L Om i)) =
      (polys (tl L Om i)).filter fun X => y ∈ X := by
    refine filter_congr fun X hX => ⟨fun h2 =>
      (self_of_not_act h i hya (mem_polys.1 hX).1 h2).1, fun h2 => mem_image.2 ⟨y, h2, ?_⟩⟩
    exact cls_not_mg hyt hy
  rw [h1]
  refine sum_congr rfl fun X hX => ?_
  rw [kI, if_pos (mem_filter.1 hX).2]

/-- 含第 0 层的块时为零（体的部分）。 -/
lemma ks_lev0' (h : Levels L Om) (hs : SmallI2 L κ₀ C p ρ M₁ M a β) {Y : Finset Blk}
    (hY : Y ⊆ tl L Om i) {x : Blk} (hx : x ∈ Y) (hx0 : x.lev = 0) : ks L Om κ₀ C p ρ i Y = 0 := by
  have hs' := hs.s156
  have hk := ks_nonneg (L := L) (Om := Om) hs'.κ_nonneg (zero_le_one.trans hs'.C_ge) hs'.p_nonneg
    hs'.ρ_nonneg i
  have h1 := ks_sum0 h hs i x
  rw [if_pos hx0] at h1
  have hg : 1 ≤ gw (γl Om M₁ i) Y := one_le_gw (one_le_γl hs.M1 i) Y
  have h3 := single_le_sum (f := fun Z => gw (γl Om M₁ i) Z * ks L Om κ₀ C p ρ i Z)
    (s := (tl L Om i).powerset.filter fun Z => x ∈ Z)
    (fun Z _ => mul_nonneg (gw_nonneg (one_le_γl hs.M1 i) Z) (hk Z))
    (mem_filter.2 ⟨mem_powerset.2 hY, hx⟩)
  have h4 := h3.trans h1
  have h5 := hk Y
  nlinarith

/-- 含第 0 层的块时为零。 -/
theorem ins_num_lev0 (h : Levels L Om) (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (hβ : 0 ≤ β) (i : ℕ)
    {y : Blk} {ω : Finset Blk → ℝ} {n : ℝ} (hω : InsN L Om M₁ i y ω n) {c m₀ : ℝ} (hc : 1 ≤ c)
    (hm : massY L Om C M₁ i y ω ≤ m₀) (hD : Dg L * (c * β + m₀) ≤ 1) {x : Blk} (hx0 : x.lev = 0)
    {Z : Finset Blk} (hZ : Z ⊆ tl L Om (i + 1)) (hx : x ∈ Z) :
    kI' L Om κ₀ C p ρ i y c ω Z = 0 := by
  have hs' := hs.s156
  have hc0 : 0 ≤ c := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hs'.C_ge
  have hkn := ks_nonneg (L := L) (Om := Om) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg i
  have hkI : ∀ Z, 0 ≤ kI' L Om κ₀ C p ρ i y c ω Z := fun Z =>
    kNew_nonneg hC0 (mul_nonneg hc0 hs'.p_nonneg) (mul_nonneg hc0 hs'.ρ_nonneg)
      (kI_nonneg hc0 hω.nonneg hkn) Z
  have hxa : x ∉ act Om (i + 1) := fun h1 => by have := (mem_act.1 h1).1; omega
  have h0 := ins_num h hs hβ i hω hc hm hD x
  rw [if_neg hxa, add_zero] at h0
  have h1 : Mx (cls L Om i) (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1))
      (kI y c ω (ks L Om κ₀ C p ρ i)) x = 0 := by
    refine sum_eq_zero fun X hX => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hX
    obtain ⟨h4, h5⟩ := self_of_not_act h i hxa (mem_polys.1 h2).1 h3
    have h6 : kI y c ω (ks L Om κ₀ C p ρ i) X = 0 := by
      unfold kI; split_ifs
      · exact hω.lev0 X x h4 hx0 h5
      · rw [ks_lev0' h hs (mem_polys.1 h2).1 h4 hx0, mul_zero]
    rw [h6, mul_zero, mul_zero]
  rw [h1] at h0
  have hg : 1 ≤ gw (γl Om M₁ (i + 1)) Z := one_le_gw (one_le_γl hs.M1 _) Z
  have h3 := (single_le_sum (f := fun Z => gw (γl Om M₁ (i + 1)) Z * kI' L Om κ₀ C p ρ i y c ω Z)
    (s := (tl L Om (i + 1)).powerset.filter fun Z => x ∈ Z)
    (fun Z _ => mul_nonneg (gw_nonneg (one_le_γl hs.M1 _) Z) (hkI Z))
    (mem_filter.2 ⟨mem_powerset.2 hZ, hx⟩)).trans h0
  have h5 := hkI Z
  nlinarith

end

end Tiling

end ConformalPhi4
