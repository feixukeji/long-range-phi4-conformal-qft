/-
命题 15.5 的归纳假设 (I2)，数值部分。

`ks i Z` 是可变尺度铺砌 `𝒯_i` 上活动度 `𝖪_i(Z)` 的数值界：体的 `Z` 用引理 15.6 的 `kb`，其余的由递推 `kNew` 得到。
结论 `ks_sum`：对一切 `i` 与一切块 `x`，`∑_{Z ∋ x} 𝖠_i(Z) ks_i(Z) ≤ β`，`𝖠_i(Z) = M₁^{2|Z_a| + |Z_f|}`，
同一个 `β` 对一切 `i` 成立。
-/
import ConformalPhi4.Num156

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Tiling

open Step ConformalPhi4.Lattice Cluster Extraction ActBound

open Classical in
section

variable {L : ℕ} {Om : ℕ → Finset (Fin 3 → ℤ)}

/-- 体的聚合物：连同邻域都在 `Ω_i` 中。 -/
def Bk (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) (Z : Finset Blk) : Prop := nb Z ⊆ act Om i

lemma Bk.sub {i : ℕ} {Z : Finset Blk} (h : Bk Om i Z) : Z ⊆ act Om i := (self_nb Z).trans h

/-- 含于 `mg` 的聚合物是体的。 -/
lemma bk_mg (h : Levels L Om) {i : ℕ} {X : Finset Blk} (hX : X ⊆ mg L Om i) : Bk Om i X := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_biUnion.1 hy
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
  obtain ⟨h1, h2, h3⟩ := mem_mg.1 (hX hx)
  refine mem_act.2 ⟨h1, h.nest i _ h3 a fun k => ?_⟩
  have h4 := mem_box.1 ha k
  have h5 := par_bound h.odd (x.pos k)
  have h6 := abs_sub_le (a k) (x.pos k) (L * par L x.pos k)
  have h7 : |x.pos k - L * par L x.pos k| = |x.pos k - L * ((x.pos k + (L : ℤ) / 2) / L)| := rfl
  have h8 : (180 : ℤ) ≤ L := by exact_mod_cast h.large
  push_cast at h4
  rw [h7] at h6; linarith

/-- `𝖪_i` 的数值界。 -/
noncomputable def ks (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (κ₀ C p ρ : ℝ) : ℕ → Finset Blk → ℝ
  | 0, _ => 0
  | i + 1, Z => if Conn (Tch L) Z then
      if Bk Om (i + 1) Z then kb L κ₀ C p ρ (i + 1) Z else
        kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i) (SmA L (act Om (i + 1)))
          C p ρ (ks L Om κ₀ C p ρ i) Z
    else 0

variable {κ₀ C p ρ : ℝ}

lemma ks_nonneg (hκ : 0 ≤ κ₀) (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) :
    ∀ i Z, 0 ≤ ks L Om κ₀ C p ρ i Z
  | 0, _ => le_rfl
  | i + 1, Z => by
    rw [ks]; split_ifs
    · exact kb_nonneg hκ hC hp hρ _ _
    · exact kNew_nonneg hC hp hρ (ks_nonneg hκ hC hp hρ i) Z
    · exact le_rfl

lemma ks_zero {i : ℕ} {Z : Finset Blk} (h : ¬ Conn (Tch L) Z) : ks L Om κ₀ C p ρ i Z = 0 := by
  cases i with
  | zero => rfl
  | succ i => rw [ks, if_neg h]

lemma ks_bk {i : ℕ} {Z : Finset Blk} (h : Conn (Tch L) Z) (hb : Bk Om i Z) :
    ks L Om κ₀ C p ρ i Z = kb L κ₀ C p ρ i Z := by
  cases i with
  | zero => rfl
  | succ i => rw [ks, if_pos h, if_pos hb]

/-- 参数的条件。 -/
structure SmallI2 (L : ℕ) (κ₀ C p ρ M₁ M a β : ℝ) : Prop where
  s156 : Small156 L κ₀ C p ρ M a
  M₁_ge : 8 * Dg L * (Real.exp 4 * C) ^ 217 ≤ M₁
  M_ge : Real.exp 4 * C * M₁ ^ 2 ≤ M
  small : a + Dg L * a + Ex (Dg L) C p ρ (M₁ ^ 2) ≤ β / 2
  Dβ : Dg L * β ≤ 1

attribute [local irreducible] Dg

/-- 按像点求和不超过按原像点求和。 -/
lemma sum_image_le' {S : Finset Blk} {q : Blk → Blk} {g : Finset Blk → ℝ} (hg : ∀ X, 0 ≤ g X)
    {x : Blk} {n b : ℝ} (hS' : ((S.filter fun y => q y = x).card : ℝ) ≤ n)
    (hb : ∀ y, ∑ X ∈ S.powerset.filter (fun X => y ∈ X), g X ≤ b) (hb0 : 0 ≤ b) :
    ∑ X ∈ (polys S).filter (fun X => x ∈ X.image q), g X ≤ n * b := by
  refine (sum_image_le S q hg x).trans ((sum_le_sum fun y _ => hb y).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hS' hb0

/-- **(I2)，数值部分**；第 0 层的块从不进入聚合物。 -/
theorem ks_sum0 (h : Levels L Om) {M₁ M a β : ℝ} (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (i : ℕ) :
    ∀ x : Blk, ∑ Z ∈ (tl L Om i).powerset.filter (fun Z => x ∈ Z),
      gw (γl Om M₁ i) Z * ks L Om κ₀ C p ρ i Z ≤ if x.lev = 0 then 0 else β := by
  have hD1 := one_le_Dg (L := L)
  have hs' := hs.s156
  have hC0 : 0 ≤ C := zero_le_one.trans hs'.C_ge
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hB1 : 1 ≤ Real.exp 4 * C := by nlinarith [hs'.C_ge]
  have hB217 : 1 ≤ (Real.exp 4 * C) ^ 217 := one_le_pow₀ hB1
  have hMB : (Real.exp 4 * C) ^ 217 ≤ M₁ := by
    refine le_trans ?_ hs.M₁_ge
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hM1 : 1 ≤ M₁ := hB217.trans hMB
  have hM0 : 0 < M₁ := by linarith
  have hEx : 0 ≤ Ex (Dg L) C p ρ (M₁ ^ 2) := by
    unfold Ex; have := hs'.p_nonneg; have := hs'.ρ_nonneg; positivity
  have ha0 := hs'.a_nonneg
  have hDa : 0 ≤ Dg L * a := by positivity
  have hβ0 : 0 ≤ β := by linarith [hs.small]
  have hkn := ks_nonneg (L := L) (Om := Om) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg
  have hkb := kb_nonneg (L := L) hs'.κ_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg
  have hγ : ∀ i x, 1 ≤ γl Om M₁ i x := one_le_γl hM1
  have hBM : 1 ≤ M := le_trans (by nlinarith [one_le_pow₀ (n := 2) hM1]) hs.M_ge
  set θ := (Real.exp 4 * C) ^ 217 / M₁ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hDθ : Dg L * θ ≤ 1 / 8 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ hM0]; linarith [hs.M₁_ge]
  have hθ8 : θ ≤ 1 / 8 := le_trans (le_mul_of_one_le_left hθ0 hD1) hDθ
  induction i with
  | zero => intro x; simp only [ks, mul_zero, sum_const_zero]; split_ifs; exacts [le_rfl, hβ0]
  | succ i ih0 =>
    have ih : ∀ x : Blk, ∑ Z ∈ (tl L Om i).powerset.filter (fun Z => x ∈ Z),
        gw (γl Om M₁ i) Z * ks L Om κ₀ C p ρ i Z ≤ β := fun x => by
      refine (ih0 x).trans ?_
      split_ifs; exacts [hβ0, le_rfl]
    set k := ks L Om κ₀ C p ρ i with hk
    set q := cls L Om i with hq
    -- 单项
    have hterm : ∀ X ∈ polys (tl L Om i), (X \ fz L Om i).Nonempty →
        gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image q) * (C ^ (X \ fz L Om i).card * k X) ≤
          (if X ⊆ mg L Om i then M ^ X.card * kb L κ₀ C p ρ i X else 0) +
            θ * (gw (γl Om M₁ i) X * k X) := by
      intro X hX hne
      have hXt := (mem_polys.1 hX).1
      have hpos : 0 ≤ θ * (gw (γl Om M₁ i) X * k X) :=
        mul_nonneg hθ0 (mul_nonneg (gw_nonneg (hγ i) X) (hkn i X))
      by_cases hc : Conn (Tch L) X
      swap
      · have : k X = 0 := ks_zero hc
        rw [this]; simp only [mul_zero, add_zero]
        split_ifs
        · exact mul_nonneg (by positivity) (hkb i X)
        · exact le_rfl
      by_cases hmg : X ⊆ mg L Om i
      · rw [if_pos hmg]
        refine le_add_of_le_of_nonneg ?_ hpos
        have h1 : k X = kb L κ₀ C p ρ i X := ks_bk hc (bk_mg h hmg)
        rw [h1, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hkb i X)
        have h2 : gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image q) =
            (Real.exp 4 * M₁ ^ 2) ^ (X.image q).card := by
          refine gw_const fun y hy => ?_
          have h3 : y ∈ act Om (i + 1) := by
            rw [← image_mg h i]; exact image_subset_image hmg hy
          rw [γe, if_neg fun h4 => fz_act_succ h4 h3, γl, if_pos h3, mul_comm]
        have h4 : 1 ≤ Real.exp 4 * M₁ ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hM1]
        rw [h2]
        calc (Real.exp 4 * M₁ ^ 2) ^ (X.image q).card * C ^ (X \ fz L Om i).card
            ≤ (Real.exp 4 * M₁ ^ 2) ^ X.card * C ^ X.card :=
              mul_le_mul (pow_le_pow_right₀ h4 card_image_le)
                (pow_le_pow_right₀ hs'.C_ge (card_le_card sdiff_subset)) (by positivity)
                (by positivity)
          _ = (Real.exp 4 * C * M₁ ^ 2) ^ X.card := by rw [← mul_pow]; ring
          _ ≤ M ^ X.card := pow_le_pow_left₀ (by positivity) hs.M_ge _
      · rw [if_neg hmg, zero_add]
        have h1 := weight_gain h i hXt hc hmg hs'.C_ge hMB hne
        rw [hθ, ← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hkn i X)
        rw [div_mul_eq_mul_div, le_div_iff₀ hM0]
        linarith
    -- 冻结的单项
    have htermF : ∀ X, X ⊆ fz L Om i → X ⊆ tl L Om i →
        gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image q) * (C ^ (X \ fz L Om i).card * k X) =
          gw (γl Om M₁ i) X * k X := by
      intro X hX hXt
      have h1 : X.image q = X := by
        conv_rhs => rw [← image_id (s := X)]
        exact image_congr fun x hx => cls_not_mg (hXt hx) fun h2 => fz_act (hX hx) (mg_act h2)
      rw [h1, sdiff_eq_empty_iff_subset.2 hX, card_empty, pow_zero, one_mul]
      congr 1
      refine prod_congr rfl fun x hx => ?_
      rw [γe, if_pos (hX hx), γl, γl, if_neg (fz_act (hX hx)), if_neg (fz_act_succ (hX hx))]
    have hsumk : ∀ y, ∑ X ∈ (tl L Om i).powerset.filter (fun X => y ∈ X),
        ((if X ⊆ mg L Om i then M ^ X.card * kb L κ₀ C p ρ i X else 0) +
          θ * (gw (γl Om M₁ i) X * k X)) ≤ a + θ * β := by
      intro y
      rw [sum_add_distrib, ← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ih y) hθ0)
      rw [← sum_filter]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
        fun X _ _ => mul_nonneg (by positivity) (hkb i X))
        (kb_sum h.odd h.large hs' i (mg L Om i) (fun l hl => (mem_mg.1 hl).1) y)
      obtain ⟨h1, h2⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨mem_powerset.2 h2, (mem_filter.1 h1).2⟩
    -- `Mx`
    have hMx1 : ∀ x ∈ act Om (i + 1),
        Mx q (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) k x ≤ Dg L * (a + θ * β) := by
      intro x hx
      have hpre : ∀ y ∈ tl L Om i, q y = x → y ∈ mg L Om i := by
        intro y hy hyx
        by_contra hn
        rw [hq, cls_not_mg hy hn] at hyx
        subst hyx
        rcases mem_tl.1 hy with h1 | h1
        · exact fz_act_succ h1 hx
        · exact act_succ h1 hx
      refine le_trans (sum_le_sum fun X hX => ?_) (sum_image_le' (fun X => ?_) ?_ hsumk
        (add_nonneg ha0 (mul_nonneg hθ0 hβ0)))
      · obtain ⟨h1, h2⟩ := mem_filter.1 hX
        refine hterm X h1 ?_
        obtain ⟨y, hy, hyx⟩ := mem_image.1 h2
        have h3 := hpre y ((mem_polys.1 h1).1 hy) hyx
        exact ⟨y, mem_sdiff.2 ⟨hy, fun h4 => fz_act h4 (mg_act h3)⟩⟩
      · refine add_nonneg ?_ (mul_nonneg hθ0 (mul_nonneg (gw_nonneg (hγ i) X) (hkn i X)))
        split_ifs
        · exact mul_nonneg (by positivity) (hkb i X)
        · exact le_rfl
      · have h1 : (tl L Om i).filter (fun y => q y = x) = (mg L Om i).filter fun y => q y = x := by
          ext y
          simp only [mem_filter]
          exact ⟨fun h2 => ⟨hpre y h2.1 h2.2, h2.2⟩,
            fun h2 => ⟨mem_tl.2 (Or.inr (mg_act h2.1)), h2.2⟩⟩
        rw [h1]
        exact (geom h i).fib x (by rw [image_mg h i]; exact hx)
    have hself : ∀ x ∈ tl L Om (i + 1), x ∉ act Om (i + 1) → ∀ X ∈ polys (tl L Om i),
        x ∈ X.image q → x ∈ X ∧ x ∉ mg L Om i := by
      intro x _ hxa X hX hxX
      obtain ⟨y, hy, hyx⟩ := mem_image.1 hxX
      have h1 : y ∉ mg L Om i := fun h2 => hxa (by
        rw [← image_mg h i, ← hyx]; exact mem_image_of_mem _ h2)
      rw [hq, cls_not_mg ((mem_polys.1 hX).1 hy) h1] at hyx
      exact hyx ▸ ⟨hy, h1⟩
    have hMx2 : ∀ x ∈ tl L Om (i + 1), x ∉ act Om (i + 1) →
        Mx q (tl L Om i) (fz L Om i) C (γl Om M₁ (i + 1)) k x ≤
          if x ∈ fz L Om i then (if x.lev = 0 then 0 else β) else θ * (if x.lev = 0 then 0 else β) := by
      intro x hx hxa
      have hsub : (polys (tl L Om i)).filter (fun X => x ∈ X.image q) ⊆
          (tl L Om i).powerset.filter (fun X => x ∈ X) := by
        intro X hX
        obtain ⟨h1, h2⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h1).1, (hself x hx hxa X h1 h2).1⟩
      have hnn : ∀ X, 0 ≤ gw (γl Om M₁ i) X * k X := fun X =>
        mul_nonneg (gw_nonneg (hγ i) X) (hkn i X)
      have hA : ∀ X ∈ (polys (tl L Om i)).filter (fun X => x ∈ X.image q),
          (X \ fz L Om i).Nonempty →
          gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image q) *
            (C ^ (X \ fz L Om i).card * k X) ≤ θ * (gw (γl Om M₁ i) X * k X) := by
        intro X hX hne
        obtain ⟨h1, h2⟩ := mem_filter.1 hX
        obtain ⟨h3, h4⟩ := hself x hx hxa X h1 h2
        have h5 := hterm X h1 hne
        rwa [if_neg fun h6 => h4 (h6 h3), zero_add] at h5
      by_cases hf : x ∈ fz L Om i
      · rw [if_pos hf]
        refine le_trans (sum_le_sum fun X hX => ?_)
          ((sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => hnn X).trans (ih0 x))
        by_cases hne : (X \ fz L Om i).Nonempty
        · exact (hA X hX hne).trans (mul_le_of_le_one_left (hnn X) (by linarith))
        · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
          exact (htermF X hne (mem_polys.1 (mem_filter.1 hX).1).1).le
      · rw [if_neg hf]
        refine le_trans (sum_le_sum fun X hX => hA X hX ⟨x, mem_sdiff.2 ⟨?_, hf⟩⟩) ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hX
          exact (hself x hx hxa X h1 h2).1
        · rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => hnn X).trans (ih0 x)) hθ0
    have hnum1 : Dg L * (a + θ * β) ≤ Dg L * a + 1 / 8 * β := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hDθ hβ0)
    have hθβ : θ * β ≤ 1 / 8 * β := mul_le_mul_of_nonneg_right hθ8 hβ0
    have hnum2 := hs.small
    have hstep := num_step (geom h i) hD1 (Sm := SmA L (act Om (i + 1)))
      (fun W hW => by rw [image_mg h i]; exact (mem_SmA.1 hW).1)
      (fun W hW => (mem_SmA.1 hW).2.2) (card_SmA_le h.odd.pos fun l hl => (mem_act.1 hl).1)
      (γ := γl Om M₁ (i + 1)) (hγ (i + 1)) (Γ := M₁ ^ 2) (one_le_pow₀ hM1)
      (fun x hx => by rw [image_mg h i] at hx; rw [γl, if_pos hx]) hC0 hs'.p_nonneg hs'.ρ_nonneg
      (hkn i) (μ := β) hs.Dβ (fun x hx => by
        rw [image_tl h i, mem_sdiff] at hx
        by_cases hxa : x ∈ act Om (i + 1)
        · have := hMx1 x hxa; linarith
        · have := hMx2 x hx.1 hxa
          rw [if_neg hx.2] at this
          have h9 : θ * (if x.lev = 0 then 0 else β) ≤ θ * β :=
            mul_le_mul_of_nonneg_left (by split_ifs; exacts [hβ0, le_rfl]) hθ0
          linarith) hβ0
    rw [image_tl h i, image_mg h i] at hstep
    have hkN : ∀ Z, 0 ≤ kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i)
        (SmA L (act Om (i + 1))) C p ρ k Z := fun Z =>
      kNew_nonneg hC0 hs'.p_nonneg hs'.ρ_nonneg (hkn i) Z
    intro x
    by_cases hx : x ∈ tl L Om (i + 1)
    swap
    · rw [sum_eq_zero]
      · split_ifs; exacts [le_rfl, hβ0]
      · intro Z hZ
        obtain ⟨h1, h2⟩ := mem_filter.1 hZ
        exact absurd (mem_powerset.1 h1 h2) hx
    by_cases hxa : x ∈ act Om (i + 1)
    · calc _ ≤ ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => x ∈ Z),
            ((if Z ⊆ act Om (i + 1) then M ^ Z.card * kb L κ₀ C p ρ (i + 1) Z else 0) +
              gw (γl Om M₁ (i + 1)) Z * kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i)
                (mg L Om i) (SmA L (act Om (i + 1))) C p ρ k Z) := by
            refine sum_le_sum fun Z _ => ?_
            have h0 : 0 ≤ gw (γl Om M₁ (i + 1)) Z := gw_nonneg (hγ (i + 1)) Z
            have h1 : 0 ≤ (if Z ⊆ act Om (i + 1) then M ^ Z.card * kb L κ₀ C p ρ (i + 1) Z
                else 0) := by
              split_ifs
              · exact mul_nonneg (by positivity) (hkb (i + 1) Z)
              · exact le_rfl
            rw [ks]
            split_ifs with hc hb h2 h2
            · refine le_add_of_le_of_nonneg ?_ (mul_nonneg h0 (hkN Z))
              refine mul_le_mul_of_nonneg_right ?_ (hkb (i + 1) Z)
              rw [gw_const (c := M₁ ^ 2) fun y hy => by rw [γl, if_pos (h2 hy)]]
              refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hs.M_ge) _
              exact le_mul_of_one_le_left (by positivity) hB1
            · exact absurd hb.sub h2
            · exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hkb (i + 1) Z))
            · rw [zero_add]
            · rw [mul_zero]
              exact add_nonneg (mul_nonneg (by positivity) (hkb (i + 1) Z)) (mul_nonneg h0 (hkN Z))
            · rw [mul_zero, zero_add]; exact mul_nonneg h0 (hkN Z)
        _ ≤ a + (Dg L * (a + θ * β) + Ex (Dg L) C p ρ (M₁ ^ 2)) := by
            rw [sum_add_distrib]
            refine add_le_add ?_ ?_
            · rw [← sum_filter]
              refine le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
                fun X _ _ => mul_nonneg (by positivity) (hkb (i + 1) X))
                (kb_sum h.odd h.large hs' (i + 1) (act Om (i + 1)) (fun l hl => (mem_act.1 hl).1) x)
              obtain ⟨h1, h2⟩ := mem_filter.1 hX
              exact mem_filter.2 ⟨mem_powerset.2 h2, (mem_filter.1 h1).2⟩
            · have h1 := hstep x
              rw [if_pos hxa] at h1
              exact h1.trans (add_le_add (hMx1 x hxa) le_rfl)
        _ ≤ _ := by
            rw [if_neg (by rw [(mem_act.1 hxa).1]; omega)]; linarith
    · calc _ ≤ ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => x ∈ Z),
            gw (γl Om M₁ (i + 1)) Z * kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i)
                (mg L Om i) (SmA L (act Om (i + 1))) C p ρ k Z := by
            refine sum_le_sum fun Z hZ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (gw_nonneg (hγ (i + 1)) Z)
            rw [ks]
            split_ifs with hc hb
            · exact absurd (hb.sub (mem_filter.1 hZ).2) hxa
            · exact le_rfl
            · exact hkN Z
        _ ≤ _ := by
            have h1 := hstep x
            rw [if_neg hxa, add_zero] at h1
            refine h1.trans ((hMx2 x hx hxa).trans ?_)
            have hb : 0 ≤ (if x.lev = 0 then 0 else β) := by split_ifs; exacts [le_rfl, hβ0]
            by_cases hf : x ∈ fz L Om i
            · rw [if_pos hf]
            · rw [if_neg hf]; exact mul_le_of_le_one_left hb (by linarith)

theorem ks_sum (h : Levels L Om) {M₁ M a β : ℝ} (hs : SmallI2 L κ₀ C p ρ M₁ M a β) (hβ : 0 ≤ β)
    (i : ℕ) (x : Blk) : ∑ Z ∈ (tl L Om i).powerset.filter (fun Z => x ∈ Z),
      gw (γl Om M₁ i) Z * ks L Om κ₀ C p ρ i Z ≤ β := by
  refine (ks_sum0 h hs i x).trans ?_
  split_ifs; exacts [hβ, le_rfl]

end

end Tiling

end ConformalPhi4
