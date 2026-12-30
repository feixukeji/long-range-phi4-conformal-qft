/-
**收缩的一步**（引理 9.7(a)、(10.2) 与引理 15.7 的“收缩”）。

锚块要合并时，提出常数 `a = dc w` 之后，新的插入 `w' = wS w` 的加权和
`≤ (θ + 余项) n`，`θ = θ_w + 2^33 K₀ λ + O(1/R) + O(β)`，其中 `λ = L^{-Δ}`，`K₀` 与 `L` 无关，
其余各项在 `M₁` 大、`ε` 小时任意小。
-/
import ConformalPhi4.InsStep

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace Bulk

variable {B : Bulk F} {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ M₁ M a β n T τ : ℝ} {i : ℕ} {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ}

attribute [local irreducible] Dg

lemma kS_smul (N : Noise F i) (S : Finset N.C) (T : ℝ) (a : 𝔽 → ℝ) (φ : 𝔽) :
    kS N S (fun φ => T * a φ) φ = T * kS N S a φ := integral_const_mul _ _

lemma tX_smul (T : ℝ) (X Z : Finset Blk) (φ : 𝔽) :
    B.tX Om V0 i (fun X φ => T * w X φ) X Z φ = T * B.tX Om V0 i w X Z φ := by
  have h1 : ∀ v : Finset Blk → 𝔽 → ℝ, 𝔼 (B.N i) (KS (B.N i) (B.cells Om i) v φ X) =
    kS (B.N i) (B.cells Om i) (v X) φ := fun _ => rfl
  rw [tX, tX, h1, h1, kS_smul]; ring

lemma tX_zero (hw : w = 0 ∨ True) {X : Finset Blk} (hX : w X = 0) (Z : Finset Blk) (φ : 𝔽) :
    B.tX Om V0 i w X Z φ = 0 := by
  have h1 : KS (B.N i) (B.cells Om i) w φ X = 0 := by funext ω; rw [KS, hX]; rfl
  rw [tX, h1, 𝔼_zero, zero_mul, mul_zero]

/-- 主项按好的与坏的聚合物分开。 -/
lemma LL0_split (hw : ∀ X, ¬ Conn (Tch L) X → w X = 0) (Z : Finset Blk) (φ : 𝔽) :
    B.LL0 Om V0 x₀ i w Z φ =
      ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), B.tX Om V0 i w X Z φ +
        ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z), B.tX Om V0 i w X Z φ := by
  rw [LL0_eq, ← sum_filter_add_sum_filter_not _ (fun X => (X ⊆ mg L Om i ∧ X.card ≤ 8))]
  rw [← sum_filter_add_sum_filter_not (((polys (tl L Om i)).filter fun X =>
    yv L Om x₀ i ∈ X ∧ X.image (cls L Om i) = Z).filter fun X => X ⊆ mg L Om i ∧ X.card ≤ 8)
    (Conn (Tch L)), ← sum_filter_add_sum_filter_not (((polys (tl L Om i)).filter fun X =>
    yv L Om x₀ i ∈ X ∧ X.image (cls L Om i) = Z).filter fun X => ¬ (X ⊆ mg L Om i ∧ X.card ≤ 8))
    (Conn (Tch L))]
  have z1 : ∀ S : Finset (Finset Blk), ∑ X ∈ S.filter (fun X => ¬ Conn (Tch L) X),
      B.tX Om V0 i w X Z φ = 0 := fun S =>
    sum_eq_zero fun X hX => tX_zero (Or.inr trivial) (hw X (mem_filter.1 hX).2) Z φ
  rw [z1, z1, add_zero, add_zero]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [mem_filter, Sg]
    constructor
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩
      exact ⟨⟨h1, h2, h4, h5, h6⟩, by rw [← up_image i h4]; exact h3⟩
    · rintro ⟨⟨h1, h2, h4, h5, h6⟩, h3⟩
      exact ⟨⟨⟨h1, h2, by rw [up_image i h4]; exact h3⟩, h4, h5⟩, h6⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [mem_filter, Sb]
    tauto

/-- **新的插入的分解**：余项、坏的主项、收缩的主项、归并的误差。 -/
lemma wS_eq (h : Levels L Om) (hT : T ≠ 0) (hw : ∀ X, ¬ Conn (Tch L) X → w X = 0) {Z : Finset Blk}
    (hZ : Z ∈ polys (tl L Om (i + 1))) (φ : 𝔽) :
    B.wS Om V0 x₀ i T w Z φ =
      T⁻¹ * (B.LL Om V0 x₀ i (fun X φ => T * w X φ) Z φ - B.LL0 Om V0 x₀ i (fun X φ => T * w X φ) Z φ) +
        ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z), B.tX Om V0 i w X Z φ +
        ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
          (B.aX Om i w X * B.errZ Z φ + B.GX Om i w X φ) -
        ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.corrF Om V0 (i + 1) (X.image (up (L := L))) Z φ := by
  have h1 : B.LL0 Om V0 x₀ i (fun X φ => T * w X φ) Z φ = T * B.LL0 Om V0 x₀ i w Z φ := by
    rw [LL0_eq, LL0_eq, mul_sum]
    exact sum_congr rfl fun X _ => tX_smul T X Z φ
  have h2 : ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), B.tX Om V0 i w X Z φ =
      ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
        (B.aX Om i w X * B.errZ Z φ + B.GX Om i w X φ) +
      ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
        B.aX Om i w X * ∏ l ∈ X.image (up (L := L)), Real.exp (-B.Vv V0 l φ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hX
    obtain ⟨_, _, h5, _⟩ := mem_filter.1 h3
    have h6 := tX_good (B := B) (V0 := V0) h i w h5 φ
    have h7 : ∏ l ∈ X.image (up (L := L)), Real.exp (-B.Vv V0 l φ) =
        ∏ l ∈ X.image (up (L := L)), Real.exp (-B.V l φ) := by
      refine prod_congr rfl fun l hl => ?_
      have := (mem_act.1 (up_act h i h5 hl)).1
      rw [Vv, if_neg (by omega)]
    rw [h4] at h6 h7 ⊢
    rw [h6, h7]; ring
  have h3 : ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.unitF Om V0 (i + 1) (X.image (up (L := L))) Z φ =
      ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
        B.aX Om i w X * ∏ l ∈ X.image (up (L := L)), Real.exp (-B.Vv V0 l φ) +
      ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.corrF Om V0 (i + 1) (X.image (up (L := L))) Z φ := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [unitF_split, mul_add]
    congr 1
    by_cases h4 : X.image (up (L := L)) = Z
    · rw [if_pos h4, if_pos h4.symm]
    · rw [if_neg h4, if_neg fun h5 => h4 h5.symm, mul_zero]
  have h4 : ∀ a b : ℝ, T⁻¹ * (a - T * b) = T⁻¹ * a - b := fun a b => by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  rw [wS, if_pos hZ, h3, h1, h4, LL0_split hw, h2]
  ring

/-- 收缩因子。 -/
noncomputable def θc (L : ℕ) (R lam K₀ M₁ β : ℝ) : ℝ :=
  θw (2 ^ Dg L) M₁ + (2 ^ 33 * K₀ * lam + 2 ^ 16 * (2 ^ 8 * (7 * 4 ^ 8 * (2 / R)))) +
    2 ^ 16 * (8 ^ 8 * (32 * Dg L * β))

/-- 新的数值界。 -/
noncomputable def ωS (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (κ₀ cP R lam K₀ : ℝ) (i : ℕ)
    (T τ : ℝ) (ω : Finset Blk → ℝ) (Z : Finset Blk) : ℝ :=
  if Conn (Tch L) Z ∧ Z ⊆ tl L Om (i + 1) then
    (τ * T)⁻¹ * kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i (yv L Om x₀ i) (1 + τ) (fun X => T * ω X) Z +
    ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
      2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) +
    ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
      (2 ^ 33 * K₀ * lam + 2 ^ 16 * (2 ^ 8 * (7 * 4 ^ 8 * (2 / R)))) * ω X +
    ∑ X ∈ Sg L Om x₀ i, 2 ^ 16 * ω X *
      cn L Om (i + 1) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) (i + 1)) (X.image (up (L := L))) Z
  else 0

lemma wS_conn (h : Levels L Om) (hw : InsF F Om x₀ M₁ i w ω n) {Z : Finset Blk}
    (hZ : ¬ Conn (Tch L) Z) : B.wS Om V0 x₀ i T w Z = 0 := by
  funext φ
  have h1 := congrFun (wN_conn (B := B) (V0 := V0) (T := T) h hw hZ) φ
  rw [wN] at h1
  rw [wS]
  split_ifs at h1 ⊢ with h2
  · rw [h1]
    have h3 : ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X *
        B.unitF Om V0 (i + 1) (X.image (up (L := L))) Z φ = 0 := by
      refine sum_eq_zero fun X hX => ?_
      obtain ⟨_, _, h5, _, h6⟩ := mem_filter.1 hX
      have h7 : Conn (Tch L) (X.image (up (L := L))) :=
        conn_image (q := up (L := L)) (fun x y hxy => tch_mono (sub_up h.odd x) (sub_up h.odd y) hxy) h6
      have h8 : B.corrF Om V0 (i + 1) (X.image (up (L := L))) Z φ = 0 := by
        refine sum_eq_zero fun 𝒜 h𝒜 => mul_eq_zero_of_right _ ?_
        exact cf_conn (g := fun Y => B.Kv Om V0 (i + 1) Y φ)
          (fun Y hY => by rw [Kv_conn h (i + 1) Y hY]; rfl) h7 hZ h𝒜
      rw [unitF_split, if_neg (fun h9 : Z = X.image (up (L := L)) => hZ (by rw [h9]; exact h7)), h8, add_zero, mul_zero]
    rw [h3]; simp
  · rfl

/-- **范数的界。** -/
theorem wS_bd (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (h0 : x₀ ∈ act Om 0)
    (hT : 0 < T) (hτ : 0 < τ) (hw : InsF F Om x₀ M₁ i w ω n) {Z : Finset Blk}
    (hZ : Z ∈ polys (tl L Om (i + 1))) :
    F.Bd Z (B.wS Om V0 x₀ i T w Z) (ωS L Om x₀ κ₀ cP R lam K₀ i T τ ω Z) := by
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hC := hs.C_ge
  have hρ := hs.s156.ρ_nonneg
  by_cases hc : Conn (Tch L) Z
  swap
  · rw [wS_conn h hw hc, ωS, if_neg fun h1 => hc h1.1]; exact (normSys F).zero Z
  have hZt := (mem_polys.1 hZ).1
  rw [ωS, if_pos ⟨hc, hZt⟩]
  have hN := normSys F
  have hk0 := kI1_nonneg (L := L) (x₀ := x₀) (Om := Om) (i := i) hκ hcP hR hT hw.num.nonneg
  -- 余项
  have b1 : F.Bd Z (fun φ => T⁻¹ * (B.LL Om V0 x₀ i (fun X φ => T * w X φ) Z φ -
      B.LL0 Om V0 x₀ i (fun X φ => T * w X φ) Z φ)) ((τ * T)⁻¹ *
        kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i (yv L Om x₀ i) (1 + τ) (fun X => T * ω X) Z) := by
    have h1 := LL_rest hE hcP hR h h0 i hk0 (Kh_bd (V0 := V0) hB hE hκ hcP hR h hT hw) hτ hZ
    have h2 := hN.smul T⁻¹ h1
    rw [abs_of_pos (inv_pos.2 hT)] at h2
    refine hN.mono h2 (le_of_eq ?_)
    have h3 : kb' (yv L Om x₀ i) τ (kI (yv L Om x₀ i) 1 (fun X => T * ω X)
        (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i)) =
        kI (yv L Om x₀ i) (1 + τ) (fun X => T * ω X) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i) := by
      funext X
      unfold kb' kI
      split_ifs
      · rfl
      · rw [one_mul]
    rw [h3, kI', mul_inv]; ring
  -- 坏的主项
  have b2 : F.Bd Z (fun φ => ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
      B.tX Om V0 i w X Z φ) (∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
      2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X)) := by
    refine hN.sum _ fun X hX => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hX
    obtain ⟨h3, h4, _⟩ := mem_filter.1 h1
    have h5 := tX_bad (V0 := V0) h hE hcP h3 (hw.bd X h3 h4) (hw.num.nonneg X)
    rwa [h2] at h5
  -- 好的主项
  have b3 : F.Bd Z (fun φ => ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
      (B.aX Om i w X * B.errZ Z φ + B.GX Om i w X φ))
      (∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
        (2 ^ 33 * K₀ * lam + 2 ^ 16 * (2 ^ 8 * (7 * 4 ^ 8 * (2 / R)))) * ω X) := by
    refine hN.sum _ fun X hX => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hX
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_filter.1 h1
    have h8 := hw.bd X h3 h4
    have h9 := GX_bd h hE hE' h5 h6 h7 h8 (hw.num.nonneg X)
    rw [h2] at h9
    have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl =>
      (mem_act.1 (up_act h i h5 (h2 ▸ hl))).1
    have hZ8 : Z.card ≤ 8 := h2 ▸ card_image_le.trans h6
    have h10 := hN.smul (B.aX Om i w X) (errZ_bd h.odd hE hR hZl hZ8)
    have h11 := hN.add h10 h9
    refine hN.mono h11 ?_
    have h12 := aX_le hE' h5 h6 h8 (hw.num.nonneg X)
    have hR0 : 0 < R := by linarith
    calc _ ≤ 2 ^ 16 * ω X * (2 ^ 8 * (7 * 4 ^ 8 * (2 / R))) + 2 ^ 33 * K₀ * lam * ω X :=
          add_le_add (mul_le_mul_of_nonneg_right h12 (by positivity)) le_rfl
      _ = _ := by ring
  -- 归并的误差
  have b4 : F.Bd Z (fun φ => ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X *
      B.corrF Om V0 (i + 1) (X.image (up (L := L))) Z φ) (∑ X ∈ Sg L Om x₀ i, 2 ^ 16 * ω X *
        cn L Om (i + 1) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) (i + 1)) (X.image (up (L := L))) Z) := by
    refine hN.sum _ fun X hX => ?_
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_filter.1 hX
    have h8 := hw.bd X h3 h4
    have h12 := aX_le hE' h5 h6 h8 (hw.num.nonneg X)
    have hk := ks_nonneg (L := L) (Om := Om) hκ (by linarith : (0 : ℝ) ≤ 2 ^ Dg L) hcP hρ (i + 1)
    have h9 := corrF_bd (V0 := V0) hE hR h hk (Kv_bd hB hE hκ hcP hR h (i + 1))
      (Z₀ := X.image (up (L := L))) (fun l hl => by
        have := (mem_act.1 (up_act h i h5 hl)).1; omega) Z
    refine hN.mono (hN.smul _ h9) (mul_le_mul_of_nonneg_right h12 (cn_nonneg hk _ _))
  have h1 := hN.sub (hN.add (hN.add b1 b2) b3) b4
  have h2 : B.wS Om V0 x₀ i T w Z = _ := funext fun φ => wS_eq h hT.ne' hw.conn hZ φ
  rw [h2]
  exact h1

/-! ### 加权和 -/

/-- 按像分组的和。 -/
lemma sum_fib_le {α : Type*} [DecidableEq α] (P : Finset (Finset Blk)) (S : Finset α)
    (e : α → Finset Blk) (g : α → ℝ) (hg : ∀ a ∈ S, 0 ≤ g a) :
    ∑ Z ∈ P, ∑ X ∈ S.filter (fun X => e X = Z), g X ≤ ∑ X ∈ S, g X := by
  have h1 : ∑ Z ∈ P, ∑ X ∈ S.filter (fun X => e X = Z), g X = ∑ X ∈ S.filter (fun X => e X ∈ P), g X := by
    rw [← sum_fiberwise_of_maps_to (s := S.filter fun X => e X ∈ P) (t := P) (g := e)
      fun X hX => (mem_filter.1 hX).2]
    refine sum_congr rfl fun Z hZ => sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hZ⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h1]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X hX _ => hg X hX

/-- 每个新块的因子 `2` 被 `e⁴` 吸收。 -/
lemma two_absorb (hM : 1 ≤ M₁) (Z : Finset Blk) :
    gw (γl Om M₁ (i + 1)) Z * 2 ^ (Z ∩ act Om (i + 1)).card ≤
      gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) Z := by
  rw [gw_γe]
  refine mul_le_mul_of_nonneg_left ?_ (gw_nonneg (one_le_γl hM _) Z)
  have h1 : (Z ∩ act Om (i + 1)).card ≤ (Z \ fz L Om i).card := card_le_card fun x hx => by
    obtain ⟨h2, h3⟩ := mem_inter.1 hx
    exact Finset.mem_sdiff.2 ⟨h2, fun h4 => fz_act_succ h4 h3⟩
  have h2 : (2 : ℝ) ≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith
  calc (2 : ℝ) ^ (Z ∩ act Om (i + 1)).card ≤ 2 ^ (Z \ fz L Om i).card :=
        pow_le_pow_right₀ (by norm_num) h1
    _ ≤ Real.exp 4 ^ (Z \ fz L Om i).card := pow_le_pow_left₀ (by norm_num) h2 _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **收缩的一步。** -/
theorem step_contract (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hβ : 0 ≤ β)
    (h0 : x₀ ∈ act Om 0) (hT : 0 < T) (hτ : 0 < τ) (hw : InsF F Om x₀ M₁ i w ω n)
    (hy : yv L Om x₀ i ∈ mg L Om i)
    (hD : Dg L * ((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * (T * n)) ≤ 1)
    (hDβ : 16 * Dg L * β ≤ 1) :
    (∃ ω', InsF F Om x₀ M₁ (i + 1) (B.wS Om V0 x₀ i T w) ω'
      (((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * (T * n)) / (τ * T) + θc L R lam K₀ M₁ β * n)) ∧
      |B.dc Om x₀ i w| ≤ 2 ^ 16 * n := by
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hC := hs.C_ge
  have hC0 : (0 : ℝ) ≤ 2 ^ Dg L := by linarith
  have hρ := hs.s156.ρ_nonneg
  have hM1 := hs.M1
  have hR0 : 0 < R := by linarith
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hE'.K₀_ge
  have hl0 := hE'.lam_pos.le
  have hD0 : (0 : ℝ) ≤ Dg L := Nat.cast_nonneg _
  set y := yv L Om x₀ i with hydef
  have hyt : y ∈ tl L Om i := yv_mem h h0 i
  have hy1 : yv L Om x₀ (i + 1) ∈ act Om (i + 1) := by
    rw [yv, ← image_mg h i]; exact mem_image_of_mem _ hy
  have hω := hw.num
  have hg1 := one_le_γl (Om := Om) hM1
  have hTn : InsN L Om M₁ i y (fun X => T * ω X) (T * n) := by
    refine ⟨fun X => mul_nonneg hT.le (hω.nonneg X), fun X hX => ?_, fun X x hx h1 h2 => ?_, ?_⟩
    · simp only [hω.conn X hX, mul_zero]
    · simp only [hω.lev0 X x hx h1 h2, mul_zero]
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hω.sum hT.le)
      rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
  have hm := massY_le h hC hs.MB (mg_act hy) hTn
  have hc1 : 1 ≤ 1 + τ := by linarith
  have hk0 := kI_nonneg (y := y) (c := 1 + τ) (by linarith)
    (fun X => mul_nonneg hT.le (hω.nonneg X)) (ks_nonneg (L := L) (Om := Om) hκ hC0 hcP hρ i)
  have hkI : ∀ Z, 0 ≤ kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y (1 + τ) (fun X => T * ω X) Z := fun Z =>
    kNew_nonneg hC0 (mul_nonneg (by linarith) hcP) (mul_nonneg (by linarith) hρ) hk0 Z
  have hks := ks_nonneg (L := L) (Om := Om) hκ hC0 hcP hρ (i + 1)
  set e₁ := 2 ^ 33 * K₀ * lam + 2 ^ 16 * (2 ^ 8 * (7 * 4 ^ 8 * (2 / R))) with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  -- 好的聚合物
  have hSg : ∀ X ∈ Sg L Om x₀ i, X ∈ (tl L Om i).powerset.filter (fun X => y ∈ X) ∧
      X ⊆ mg L Om i ∧ X.card ≤ 8 := fun X hX => by
    obtain ⟨h3, h4, h5, h6, _⟩ := mem_filter.1 hX
    exact ⟨mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h3).1, h4⟩, h5, h6⟩
  have hnn : ∀ X, 0 ≤ gw (γl Om M₁ i) X * ω X := fun X =>
    mul_nonneg (gw_nonneg (hg1 i) X) (hω.nonneg X)
  have hSgn : ∑ X ∈ Sg L Om x₀ i, gw (γl Om M₁ i) X * ω X ≤ n :=
    (sum_le_sum_of_subset_of_nonneg (fun X hX => (hSg X hX).1) fun X _ _ => hnn X).trans hω.sum
  have hup : ∀ X ∈ Sg L Om x₀ i, gw (γl Om M₁ (i + 1)) (X.image (up (L := L))) ≤ gw (γl Om M₁ i) X := by
    intro X hX
    have h5 := (hSg X hX).2.1
    rw [gw_const (c := M₁ ^ 2) fun x hx => by rw [γl, if_pos (up_act h i h5 hx)],
      gw_const (c := M₁ ^ 2) fun x hx => by rw [γl, if_pos (mg_act (h5 hx))]]
    exact pow_le_pow_right₀ (one_le_pow₀ hM1) card_image_le
  have hn0 : 0 ≤ n := (sum_nonneg fun X _ => hnn X).trans hω.sum
  refine ⟨⟨ωS L Om x₀ κ₀ cP R lam K₀ i T τ ω, ⟨fun Z => ?_, fun Z hZ => ?_, fun Z x hx hx0 _ => ?_, ?_⟩,
    fun Z hZ _ => wS_bd hB hE hE' hR h hs h0 hT hτ hw hZ, fun Z hZ => ?_, fun Z hZ => wS_conn h hw hZ⟩, ?_⟩
  · rw [ωS]; split_ifs
    · refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (hkI Z))
        (sum_nonneg fun X _ => ?_)) (sum_nonneg fun X _ => mul_nonneg he₁0 (hω.nonneg X)))
        (sum_nonneg fun X _ => mul_nonneg (mul_nonneg (by norm_num) (hω.nonneg X)) (cn_nonneg hks _ _))
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hC0 _) (hω.nonneg X))
    · exact le_rfl
  · rw [ωS, if_neg fun h1 => hZ h1.1]
  · rw [ωS]; split_ifs with h1
    swap
    · rfl
    have hxa : x ∉ act Om (i + 1) := fun h2 => by have := (mem_act.1 h2).1; omega
    rw [ins_num_lev0 h hs hβ i hTn hc1 hm hD hx0 h1.2 hx, mul_zero, zero_add, sum_eq_zero, zero_add,
      sum_eq_zero, zero_add, sum_eq_zero]
    · intro X hX
      have h5 := (hSg X hX).2.1
      rw [cn_lev0 (fun Y hY x hx hx0 => ks_lev0' h hs hY hx hx0) (fun l hl => by
        have := (mem_act.1 (up_act h i h5 hl)).1; omega) hx hx0, mul_zero]
    · intro X hX
      obtain ⟨h2, h3⟩ := mem_filter.1 hX
      exact absurd (up_act h i (hSg X h2).2.1 (h3 ▸ hx)) hxa
    · intro X hX
      obtain ⟨h2, h3⟩ := mem_filter.1 hX
      obtain ⟨h4, _⟩ := mem_filter.1 h2
      obtain ⟨h5, h6⟩ := self_of_not_act h i hxa (mem_polys.1 h4).1 (h3 ▸ hx)
      rw [hω.lev0 X x h5 hx0 h6]; ring
  · -- 加权和
    set P := (tl L Om (i + 1)).powerset.filter fun Z => yv L Om x₀ (i + 1) ∈ Z with hP
    have hgZ : ∀ Z, 0 ≤ gw (γl Om M₁ (i + 1)) Z := fun Z => gw_nonneg (hg1 _) Z
    have s1 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z * ((τ * T)⁻¹ *
        kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y (1 + τ) (fun X => T * ω X) Z) ≤
        ((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * (T * n)) / (τ * T) := by
      have h1 := ins_num_act h hs hβ i hTn hc1 hm hD hy1
      rw [div_eq_inv_mul]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
      rw [mul_sum]; exact sum_congr rfl fun Z _ => by ring
    have s2 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
        ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
          2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) ≤
        θw (2 ^ Dg L) M₁ * n := by
      have h1 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
          ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
            2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) ≤
          ∑ Z ∈ P, ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
            θw (2 ^ Dg L) M₁ * (gw (γl Om M₁ i) X * ω X) := by
        refine sum_le_sum fun Z _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun X hX => ?_
        obtain ⟨h2, h3⟩ := mem_filter.1 hX
        obtain ⟨h4, h5, h6, h7⟩ := mem_filter.1 h2
        have h8 := mass_one h hC hs.MB i (mem_polys.1 h4).1 h6
          ⟨y, Finset.mem_sdiff.2 ⟨h5, fun h9 => fz_act h9 (mg_act hy)⟩⟩
        rw [if_neg h7, h3] at h8
        have h9 := two_absorb (L := L) (Om := Om) (i := i) hM1 Z
        calc _ = gw (γl Om M₁ (i + 1)) Z * 2 ^ (Z ∩ act Om (i + 1)).card *
              ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) := by ring
          _ ≤ gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) Z *
              ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) :=
              mul_le_mul_of_nonneg_right h9 (mul_nonneg (pow_nonneg hC0 _) (hω.nonneg X))
          _ = gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) Z *
              (2 ^ Dg L) ^ (X \ fz L Om i).card * ω X := by ring
          _ ≤ θw (2 ^ Dg L) M₁ * gw (γl Om M₁ i) X * ω X :=
              mul_le_mul_of_nonneg_right h8 (hω.nonneg X)
          _ = _ := by ring
      have hθ0 := θw_nonneg hC hM1
      refine h1.trans ((sum_fib_le P _ _ _ fun X _ => mul_nonneg hθ0 (hnn X)).trans ?_)
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
        fun X _ _ => hnn X) hω.sum) hθ0
      obtain ⟨h4, h5, _⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h4).1, h5⟩
    have s3 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
        ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), e₁ * ω X ≤ e₁ * n := by
      have h1 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
          ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), e₁ * ω X ≤
          ∑ Z ∈ P, ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
            e₁ * (gw (γl Om M₁ i) X * ω X) := by
        refine sum_le_sum fun Z _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun X hX => ?_
        obtain ⟨h2, h3⟩ := mem_filter.1 hX
        have h4 := hup X h2
        rw [h3] at h4
        calc _ = e₁ * (gw (γl Om M₁ (i + 1)) Z * ω X) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (hω.nonneg X)) he₁0
      refine h1.trans ((sum_fib_le P _ _ _ fun X _ => mul_nonneg he₁0 (hnn X)).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hSgn he₁0
    have s4 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z * ∑ X ∈ Sg L Om x₀ i, 2 ^ 16 * ω X *
        cn L Om (i + 1) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) (i + 1)) (X.image (up (L := L))) Z ≤
        2 ^ 16 * (8 ^ 8 * (32 * Dg L * β)) * n := by
      simp only [mul_sum]
      rw [sum_comm]
      calc _ ≤ ∑ X ∈ Sg L Om x₀ i, 2 ^ 16 * (8 ^ 8 * (32 * Dg L * β)) * (gw (γl Om M₁ i) X * ω X) := by
            refine sum_le_sum fun X hX => ?_
            have h5 := (hSg X hX).2.1
            have h6 := corr_sum h (hg1 (i + 1)) hks hβ (ks_sum h hs hβ (i + 1)) hDβ
              ((up_act h i h5).trans fun x hx => mem_tl.2 (Or.inr hx))
              (card_image_le.trans (hSg X hX).2.2) P
            have h7 : 0 ≤ 2 ^ 16 * ω X := mul_nonneg (by norm_num) (hω.nonneg X)
            have h8 : 0 ≤ 8 ^ 8 * (32 * (Dg L : ℝ) * β) := by positivity
            calc _ = 2 ^ 16 * ω X * ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z * cn L Om (i + 1)
                  (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) (i + 1)) (X.image (up (L := L))) Z := by
                  rw [mul_sum]; exact sum_congr rfl fun Z _ => by ring
              _ ≤ 2 ^ 16 * ω X * (gw (γl Om M₁ i) X * (8 ^ 8 * (32 * Dg L * β))) :=
                  mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_right (hup X hX) h8)) h7
              _ = _ := by ring
        _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left hSgn (by positivity)
    have h1 : ∀ Z ∈ P, gw (γl Om M₁ (i + 1)) Z * ωS L Om x₀ κ₀ cP R lam K₀ i T τ ω Z ≤
        gw (γl Om M₁ (i + 1)) Z * ((τ * T)⁻¹ *
          kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y (1 + τ) (fun X => T * ω X) Z) +
        gw (γl Om M₁ (i + 1)) Z *
          ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
          2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) +
        gw (γl Om M₁ (i + 1)) Z *
          ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), e₁ * ω X +
        gw (γl Om M₁ (i + 1)) Z * ∑ X ∈ Sg L Om x₀ i, 2 ^ 16 * ω X *
          cn L Om (i + 1) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) (i + 1)) (X.image (up (L := L))) Z := by
      intro Z _
      rw [← mul_add, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hgZ Z)
      rw [ωS]; split_ifs
      · exact le_rfl
      · refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (hkI Z))
          (sum_nonneg fun X _ => ?_)) (sum_nonneg fun X _ => mul_nonneg he₁0 (hω.nonneg X)))
          (sum_nonneg fun X _ => mul_nonneg (mul_nonneg (by norm_num) (hω.nonneg X))
            (cn_nonneg hks _ _))
        exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hC0 _) (hω.nonneg X))
    refine (sum_le_sum h1).trans ?_
    have h2 : θc L R lam K₀ M₁ β = θw (2 ^ Dg L) M₁ + e₁ + 2 ^ 16 * (8 ^ 8 * (32 * Dg L * β)) := rfl
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h2]
    exact (add_le_add (add_le_add (add_le_add s1 s2) s3) s4).trans (le_of_eq (by ring))
  · funext φ; rw [wS, if_neg hZ]; rfl
  · -- 常数
    rw [dc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ X ∈ Sg L Om x₀ i, |B.aX Om i w X| ≤
        ∑ X ∈ Sg L Om x₀ i, 2 ^ 16 * (gw (γl Om M₁ i) X * ω X) := by
      refine sum_le_sum fun X hX => ?_
      obtain ⟨h3, h4, h5, h6, h7⟩ := mem_filter.1 hX
      refine (aX_le hE' h5 h6 (hw.bd X h3 h4) (hω.nonneg X)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_mul_of_one_le_left (hω.nonneg X) (one_le_gw (hg1 i) X)
    refine h1.trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hSgn (by norm_num)

end Bulk

end

end Flow

end ConformalPhi4
