/-
**命题 15.5**：可变尺度的配分函数。

`Zi J Φ` 是对第 `0, …, J-1` 层未揭示的噪声逐层积分所得的 `Z_𝔈(Φ)`。对正则的 `Φ`，

  `-ln Z_𝔈 = E(Ω) + ∑_x V_x(Φ) + ∑_Y j_Y(Φ)`，`∑_{Y ∋ x} ‖j_Y‖ ≤ 6 β`，

`j_Y` 只依赖 `Y` 上的场，支在由层 `≥ 1` 的块组成的连通的 `Y` 上；界与 `J`、`Ω` 无关。
前提只有：无穷体积的流的定义（`Bulk`、`IsFlow`）、附录 B 的估计（`Bulk.Est`）、参数的小性（`SmallI2`）。
-/
import ConformalPhi4.VarFlow
import ConformalPhi4.GasTerm

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step Jet Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice ActBound GasLog

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

/-- `𝒯_i` 中与 `x` 接触的块的个数。 -/
lemma deg_tl {Om : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) (i : ℕ) {x : Blk}
    (hx : x ∈ tl L Om i) : ((tl L Om i).filter (Tch L x)).card ≤ 2 * Dg L := by
  have hlev : ∀ {x y : Blk}, x ∈ tl L Om i → y ∈ tl L Om i → Tch L x y → y.lev ≤ x.lev + 1 := by
    intro x y hx hy ht
    by_contra hlt
    push Not at hlt
    have hyO : y.pos ∈ Om y.lev := by
      rcases mem_tl.1 hy with h1 | h1
      · exact (mem_fz.1 h1).2.1
      · obtain ⟨h2, h3⟩ := mem_act.1 h1; rw [h2]; exact h3
    have hyi : y.lev ≤ i := by
      rcases mem_tl.1 hy with h1 | h1
      · exact (mem_fz.1 h1).1.le
      · exact (mem_act.1 h1).1.le
    have hxf : x ∈ fz L Om i := by
      rcases mem_tl.1 hx with h1 | h1
      · exact h1
      · have := (mem_act.1 h1).1; omega
    obtain ⟨_, h3, h4⟩ := mem_fz.1 hxf
    refine not_tch_fz h (i := y.lev - 1) (mem_fz.2 ⟨by omega, h3, h4⟩) (n := y) ?_ ht
    have : y.lev - 1 + 1 = y.lev := by omega
    rw [this]; exact mem_act.2 ⟨rfl, hyO⟩
  have h1 : (tl L Om i).filter (Tch L x) ⊆
      ((tl L Om i).filter fun y => (y.lev = x.lev ∨ y.lev = x.lev + 1) ∧ Tch L x y) ∪
      ((tl L Om i).filter fun y => (y.lev = x.lev - 1 ∨ y.lev = x.lev - 1 + 1) ∧ Tch L x y) := by
    intro y hy
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    have h4 := hlev hx h2 h3
    have h5 := hlev h2 hx (tch_symm h3)
    rw [mem_union, mem_filter, mem_filter]
    by_cases h6 : x.lev ≤ y.lev
    · exact Or.inl ⟨h2, by omega, h3⟩
    · exact Or.inr ⟨h2, by omega, h3⟩
  have h2 : 2 * (2 * L + 1) ^ 3 ≤ Dg L := Nat.le_add_right _ _
  have h3 := card_tch_le h (i := x.lev) (x := x) (Or.inl rfl)
    (S := (tl L Om i).filter fun y => (y.lev = x.lev ∨ y.lev = x.lev + 1) ∧ Tch L x y)
    fun y hy => (mem_filter.1 hy).2
  have h4 := card_tch_le h (i := x.lev - 1) (x := x) (by omega)
    (S := (tl L Om i).filter fun y => (y.lev = x.lev - 1 ∨ y.lev = x.lev - 1 + 1) ∧ Tch L x y)
    fun y hy => (mem_filter.1 hy).2
  have h5 := card_union_le
    ((tl L Om i).filter fun y => (y.lev = x.lev ∨ y.lev = x.lev + 1) ∧ Tch L x y)
    ((tl L Om i).filter fun y => (y.lev = x.lev - 1 ∨ y.lev = x.lev - 1 + 1) ∧ Tch L x y)
  have h6 := card_le_card h1
  omega

attribute [local irreducible] Dg

namespace Bulk

variable {F : Fld 𝔽 L} (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ)

/-- 逐层积分：`Zi 0 = e^{-V}`，`Zi (i+1)` 是再对第 `i` 层未揭示的噪声积分。`Zi J Φ` 就是 `Z_𝔈`，`Φ` 是
已揭示的噪声产生的场。 -/
noncomputable def Zi : ℕ → 𝔽 → ℝ
  | 0, φ => ∏ x ∈ act Om 0, Real.exp (-V0 x φ)
  | i + 1, φ => ∫ ω, Zi i ((B.N i).fs (B.cells Om i) ω + φ) ∂(B.N i).P

/-- 正则的场（在 `Y` 的层 `≥ 1` 的块上）：调节子与 `e^{V}` 有界。 -/
def Reg (B : Bulk F) (C₁ : ℝ) (Y : Finset Blk) (Φ : 𝔽) : Prop :=
  ∀ x ∈ Y, 1 ≤ x.lev → ∀ f, F.p x f ≤ 1 →
    F.G x Φ * J (fun s : ℝ => ((Real.exp (B.V x (Φ + s • f)) : ℝ) : ℂ)) 0 ≤ C₁

/-- 末端的聚合物活动度 `z(Y) = 𝖪_J(Y) e^{V(Y)}`。 -/
noncomputable def zz (i : ℕ) (Y : Finset Blk) (φ : 𝔽) : ℝ :=
  B.Kv Om V0 i Y φ * ∏ x ∈ Y, Real.exp (B.Vv V0 x φ)

/-- **`j_Y`**。 -/
noncomputable def jY (i : ℕ) (Y : Finset Blk) (φ : 𝔽) : ℝ :=
  -jj (Tch L) (fun Z => B.zz Om V0 i Z φ) Y

/-- 真空能，只依赖 `Ω`。 -/
noncomputable def EΩ (i : ℕ) : ℝ := -∑ j ∈ range i, ∑ l ∈ act Om (j + 1), B.E0 l

variable {B Om V0} {κ₀ cP R M₁ M a β C₁ ρ : ℝ}

lemma tl_zero : tl L Om 0 = act Om 0 := by
  ext x; rw [mem_tl, mem_fz]
  exact ⟨fun h => h.resolve_left fun h1 => absurd h1.1 (Nat.not_lt_zero _), Or.inr⟩

/-- **(15.11)**：逐层积分的精确公式。 -/
theorem Zi_eq (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x) :
    ∀ (i : ℕ) (φ : 𝔽), B.Zi Om V0 i φ = Real.exp (-B.EΩ Om i) * B.ZZ Om V0 i φ := by
  intro i
  induction i with
  | zero =>
    intro φ
    have h1 : B.ZZ Om V0 0 φ = ∏ x ∈ act Om 0, Real.exp (-V0 x φ) := by
      rw [ZZ, gasOn, sum_eq_single_of_mem ∅]
      · rw [prod_empty, mul_one, tl_zero, U, biUnion_empty, Finset.sdiff_empty]
        refine prod_congr rfl fun x hx => ?_
        rw [Vv, if_pos (mem_act.1 hx).1]
      · exact mem_fams.2 ⟨fun Y hY => absurd hY (notMem_empty _), fun Y hY =>
          absurd hY (notMem_empty _), fun Y hY => absurd hY (notMem_empty _)⟩
      · intro 𝒴 _ hne
        obtain ⟨Y, hY⟩ := nonempty_iff_ne_empty.2 hne
        rw [prod_eq_zero hY rfl, mul_zero]
    rw [h1, Zi, EΩ]; simp
  | succ i ih =>
    intro φ
    rw [Zi]
    simp only [ih]
    rw [integral_const_mul, one_step hB hE hκ hcP hR h hV0 hV00 i φ, ← mul_assoc]
    congr 1
    rw [cE, ← Real.exp_sum, ← Real.exp_add, EΩ, EΩ, sum_range_succ]
    congr 1; ring

/-- 聚合物气体与 `Ξ`。 -/
lemma ZZ_eq (hrefl : ∀ x, Tch L x x) (i : ℕ) (φ : 𝔽) : B.ZZ Om V0 i φ =
    Real.exp (-∑ x ∈ tl L Om i, B.Vv V0 x φ) *
      Xi (Tch L) (fun Z => B.zz Om V0 i Z φ) (tl L Om i) := by
  have h1 := gasOn_const (Tch L) hrefl (tl L Om i) (fun _ => 1)
    (fun x => Real.exp (-B.Vv V0 x φ)) (fun _ _ => (Real.exp_pos _).ne')
    (fun Z => B.Kv Om V0 i Z φ)
  simp only [mul_one] at h1
  rw [ZZ, h1, ← Real.exp_sum, sum_neg_distrib]
  congr 1
  rw [gasOn, Xi]
  refine sum_congr rfl fun 𝒴 _ => ?_
  rw [prod_const_one, one_mul]
  refine prod_congr rfl fun Y _ => ?_
  rw [zz, mul_comm, ← prod_inv_distrib]
  congr 1
  exact prod_congr rfl fun x _ => by rw [Real.exp_neg, inv_inv]

lemma nice_Kv (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (i : ℕ) (Y : Finset Blk) : F.Nice Y (B.Kv Om V0 i Y) := by
  by_cases hY : Y ∈ polys (tl L Om i)
  · exact (Kv_bd hB hE hκ hcP hR h i Y hY).1
  · have h1 : B.Kv Om V0 i Y = 0 := by
      by_cases hYt : Y ⊆ tl L Om i
      · exact Kv_conn h i Y fun hc => hY (mem_polys.2 ⟨hYt, hc.1⟩)
      · exact Kv_sub h i Y hYt
    rw [h1]; exact nice_const _ 0

lemma nice_zz (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (hV0 : ∀ x, F.Nice {x} (V0 x)) (i : ℕ) (Y : Finset Blk) :
    F.Nice Y (B.zz Om V0 i Y) :=
  (nice_Kv hB hE hκ hcP hR h i Y).mul (Nice.prod _ fun x hx =>
    (nice_Vv hV0 x).exp.mono (singleton_subset_iff.2 hx))

/-- 活动度为零：含第 0 层的块，或不连通。 -/
lemma zz_zero (h : Levels L Om) {i : ℕ} {Y : Finset Blk} (hY : ¬ Conn (Tch L) Y) (φ : 𝔽) :
    B.zz Om V0 i Y φ = 0 := by
  rw [zz, Kv_conn h i Y hY]; exact zero_mul _

lemma ks_lev0 (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hM₁ : 1 ≤ M₁)
    {i : ℕ} {Y : Finset Blk} (hY : Y ⊆ tl L Om i) {x : Blk} (hx : x ∈ Y) (hx0 : x.lev = 0) :
    ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i Y = 0 := by
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  have hk := ks_nonneg (L := L) (Om := Om) hs.s156.κ_nonneg h2 hs.s156.p_nonneg hs.s156.ρ_nonneg i
  have h1 := ks_sum0 h hs i x
  rw [if_pos hx0] at h1
  have hg : 1 ≤ gw (γl Om M₁ i) Y := one_le_gw (one_le_γl hM₁ i) Y
  have h3 := single_le_sum (f := fun Z => gw (γl Om M₁ i) Z * ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i Z)
    (s := (tl L Om i).powerset.filter fun Z => x ∈ Z)
    (fun Z _ => mul_nonneg (gw_nonneg (one_le_γl hM₁ i) Z) (hk Z))
    (mem_filter.2 ⟨mem_powerset.2 hY, hx⟩)
  have h4 := h3.trans h1
  have h5 := hk Y
  nlinarith

lemma zz_lev0 (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R) (h : Levels L Om)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hM₁ : 1 ≤ M₁) {i : ℕ} {Y : Finset Blk}
    {x : Blk} (hx : x ∈ Y) (hx0 : x.lev = 0) (φ : 𝔽) : B.zz Om V0 i Y φ = 0 := by
  have h1 : B.Kv Om V0 i Y φ = 0 := by
    by_cases hY : Y ⊆ tl L Om i
    · have h2 := (Kv_bd (V0 := V0) hB hE hs.s156.κ_nonneg hs.s156.p_nonneg hR h i Y
        (mem_polys.2 ⟨hY, ⟨x, hx⟩⟩)).val φ
      rw [ks_lev0 h hs hM₁ hY hx hx0, zero_mul] at h2
      exact abs_nonpos_iff.1 h2
    · rw [Kv_sub h i Y hY]; rfl
  rw [zz, h1, zero_mul]

/-- 参数的条件。 -/
structure SmallEnd (L : ℕ) (C₁ M₁ β ρ : ℝ) : Prop where
  C₁_ge : 1 ≤ C₁
  ρ_ge : 32 * Dg L ≤ ρ
  M₁_ge : ρ * 2 ^ (2 * Dg L) * C₁ ≤ M₁
  β_nonneg : 0 ≤ β
  β_le : β ≤ 1 / 4

lemma SmallEnd.ρ1 (he : SmallEnd L C₁ M₁ β ρ) : 1 < ρ := by
  have h1 := one_le_Dg (L := L); have := he.ρ_ge; linarith

lemma SmallEnd.M1 (he : SmallEnd L C₁ M₁ β ρ) : 1 ≤ M₁ := by
  refine le_trans ?_ he.M₁_ge
  have h1 : (1 : ℝ) ≤ 2 ^ (2 * Dg L) := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ ρ * 2 ^ (2 * Dg L) := by nlinarith [he.ρ1]
  nlinarith [he.C₁_ge]

/-- 沿直线的收敛条件，区域取 `Y`。 -/
lemma hypR (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R) (h : Levels L Om)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (he : SmallEnd L C₁ M₁ β ρ)
    (hV0 : ∀ x, F.Nice {x} (V0 x)) {i : ℕ} {Y : Finset Blk} (hY : Y ⊆ tl L Om i) {Φ f : 𝔽}
    (hΦ : B.Reg C₁ Y Φ) (hf : ∀ x ∈ Y, F.p x f ≤ 1) :
    HypR (Tch L) Y (2 * Dg L) (fun Z s => ((B.zz Om V0 i Z (Φ + s • f) : ℝ) : ℂ))
      (fun Z => ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i Z * C₁ ^ Z.card) β ρ := by
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hk := ks_nonneg (L := L) (Om := Om) hκ h2 hcP hs.s156.ρ_nonneg i
  have hC0 : 0 ≤ C₁ := zero_le_one.trans he.C₁_ge
  refine ⟨tch_refl h.odd.pos, fun _ _ => tch_symm, fun x hx => ?_, fun Z =>
    ((nice_zz hB hE hκ hcP hR h hV0 i Z).d2 Φ f 0).two, fun Z hZ => ?_, fun b hb => ?_, he.β_le, he.ρ1⟩
  · exact (card_le_card (filter_subset_filter _ hY)).trans (deg_tl h i (hY hx))
  · by_cases hZ0 : ∃ x ∈ Z, x.lev = 0
    · obtain ⟨x, hx, hx0⟩ := hZ0
      have h3 : ∀ φ, B.zz Om V0 i Z φ = 0 := zz_lev0 hB hE hR h hs he.M1 hx hx0
      simp only [h3]
      simpa using mul_nonneg (hk Z) (pow_nonneg hC0 _)
    push Not at hZ0
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · have h3 : ∀ φ, B.zz Om V0 i ∅ φ = 0 := zz_zero h fun hc => by simpa using hc.1
      simp only [h3]
      simpa using hk ∅
    have hKb := Kv_bd (V0 := V0) hB hE hκ hcP hR h i Z (mem_polys.2 ⟨hZ.trans hY, hne⟩)
    have hfZ : ∀ x ∈ Z, F.p x f ≤ 1 := fun x hx => hf x (hZ hx)
    have d1 := (hKb.1.d2 Φ f 0).two
    have d2 : ∀ x ∈ Z, D2at (fun s : ℝ => ((Real.exp (B.Vv V0 x (Φ + s • f)) : ℝ) : ℂ)) 0 :=
      fun x _ => ((nice_Vv hV0 x).exp.d2 Φ f 0).two
    simp only [zz, Complex.ofReal_mul, Complex.ofReal_prod]
    calc _ ≤ _ := J_mul_le d1 (D2at.prod Z d2)
      _ ≤ (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i Z * ∏ x ∈ Z, F.G x Φ) *
          ∏ x ∈ Z, J (fun s : ℝ => ((Real.exp (B.Vv V0 x (Φ + s • f)) : ℝ) : ℂ)) 0 :=
          mul_le_mul ((JetK.J_two _ _).trans (hKb.2 Φ f hfZ)) (J_prod_le Z d2) (J_nonneg _ _)
            (mul_nonneg (hk Z) (F.prod_G_nonneg _ _))
      _ = ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i Z * ∏ x ∈ Z, (F.G x Φ *
          J (fun s : ℝ => ((Real.exp (B.Vv V0 x (Φ + s • f)) : ℝ) : ℂ)) 0) := by
          rw [prod_mul_distrib, mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (hk Z)
          rw [← prod_const]
          refine prod_le_prod (fun x _ => mul_nonneg (F.G_pos _ _).le (J_nonneg _ _)) fun x hx => ?_
          have h3 := hZ0 x hx
          have h4 : ∀ φ, B.Vv V0 x φ = B.V x φ := fun φ => by rw [Vv, if_neg h3]
          simp only [h4]
          exact hΦ x (hZ hx) (by omega) f (hfZ x hx)
  · refine le_trans (sum_le_sum fun Z hZ => ?_) ((sum_le_sum_of_subset_of_nonneg
      (fun Z hZ => ?_) fun Z _ _ => ?_).trans (ks_sum h hs he.β_nonneg i b))
    · have h3 : (ρ * 2 ^ (2 * Dg L)) ^ Z.card * C₁ ^ Z.card ≤ gw (γl Om M₁ i) Z := by
        rw [← mul_pow, gw, ← prod_const]
        refine prod_le_prod (fun _ _ => by have := he.ρ1; positivity) fun x _ => ?_
        refine he.M₁_ge.trans ?_
        unfold γl; split_ifs
        · have := he.M1; nlinarith
        · exact le_rfl
      calc _ = (ρ * 2 ^ (2 * Dg L)) ^ Z.card * C₁ ^ Z.card *
            ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i Z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hk Z)
    · obtain ⟨h3, h4⟩ := mem_filter.1 hZ
      exact mem_filter.2 ⟨mem_powerset.2 ((mem_powerset.1 h3).trans hY), h4⟩
    · exact mul_nonneg (gw_nonneg (one_le_γl he.M1 i) Z) (hk Z)

/-- `‖j_Y‖` 的界，与场无关。 -/
noncomputable def bY (β ρ : ℝ) (Y : Finset Blk) : ℝ := 6 * β * Y.card * (2 / ρ) ^ Y.card

/-- **命题 15.5。** -/
theorem prop_15_5 (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R) (h : Levels L Om)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (he : SmallEnd L C₁ M₁ β ρ)
    (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x) (i : ℕ) :
    -- 公式
    (∀ Φ, B.Reg C₁ (tl L Om i) Φ → 0 < B.Zi Om V0 i Φ ∧
      -Real.log (B.Zi Om V0 i Φ) = B.EΩ Om i + ∑ x ∈ tl L Om i, B.Vv V0 x Φ +
        ∑ Y ∈ (tl L Om i).powerset, B.jY Om V0 i Y Φ) ∧
    -- `j_Y` 只依赖 `Y` 上的场
    (∀ Y Φ Ψ, (∀ x ∈ Y, F.p x (Φ - Ψ) = 0) → B.jY Om V0 i Y Φ = B.jY Om V0 i Y Ψ) ∧
    -- 支在层 `≥ 1` 的块的连通并上
    (∀ Y ⊆ tl L Om i, ∀ Φ, B.Reg C₁ Y Φ → ¬ (Conn (Tch L) Y ∧ ∀ x ∈ Y, 1 ≤ x.lev) →
      B.jY Om V0 i Y Φ = 0) ∧
    -- 范数的界
    (∀ Y ⊆ tl L Om i, ∀ Φ, B.Reg C₁ Y Φ → ∀ f, (∀ x ∈ Y, F.p x f ≤ 1) →
      D2at (fun s : ℝ => ((B.jY Om V0 i Y (Φ + s • f) : ℝ) : ℂ)) 0 ∧
      J (fun s : ℝ => ((B.jY Om V0 i Y (Φ + s • f) : ℝ) : ℂ)) 0 ≤ bY β ρ Y) ∧
    (∀ x, ∑ Y ∈ ((tl L Om i).powerset.filter (Conn (Tch L))).filter (fun Y => x ∈ Y), bY β ρ Y ≤
      6 * β) := by
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hrefl : ∀ x, Tch L x x := tch_refl h.odd.pos
  have hsymm : ∀ x y, Tch L x y → Tch L y x := fun _ _ => tch_symm
  have hf0 : ∀ Y : Finset Blk, ∀ x ∈ Y, F.p x (0 : 𝔽) ≤ 1 := fun _ x _ => by
    rw [map_zero]; exact zero_le_one
  have hpos : ∀ Y ⊆ tl L Om i, ∀ Φ, B.Reg C₁ Y Φ → ∀ S ⊆ Y,
      0 < Xi (Tch L) (fun Z => B.zz Om V0 i Z Φ) S := by
    intro Y hY Φ hΦ S hS
    have h1 := Xi_pos (hypR hB hE hR h hs he hV0 hY hΦ (hf0 Y)) S hS
    simpa using h1
  refine ⟨fun Φ hΦ => ?_, fun Y Φ Ψ hΦΨ => ?_, fun Y hY Φ hΦ hn => ?_, fun Y hY Φ hΦ f hf => ?_,
    fun x => ?_⟩
  · have h1 := hpos _ subset_rfl Φ hΦ _ subset_rfl
    rw [Zi_eq hB hE hκ hcP hR h hV0 hV00 i Φ, ZZ_eq hrefl]
    refine ⟨mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) h1), ?_⟩
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) h1).ne', Real.log_exp,
      Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp, ← sum_jj]
    simp only [jY, sum_neg_distrib]; ring
  · rw [jY, jY]
    congr 1
    refine sum_congr rfl fun S hS => ?_
    congr 2
    refine sum_congr rfl fun 𝒴 h𝒴 => prod_congr rfl fun Z hZ => ?_
    exact (nice_zz hB hE hκ hcP hR h hV0 i Z).loc _ _ fun x hx =>
      hΦΨ x (mem_powerset.1 hS ((mem_fams.1 h𝒴).1 Z hZ hx))
  · rw [jY, neg_eq_zero]
    by_cases hc : Conn (Tch L) Y
    · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Y, x.lev = 0 := by
        by_contra h1; push Not at h1
        exact hn ⟨hc, fun x hx => Nat.one_le_iff_ne_zero.2 (h1 x hx)⟩
      exact jj_zero_of hrefl hsymm hx fun Z _ hxZ => zz_lev0 hB hE hR h hs he.M1 hxZ hx0 Φ
    · exact jj_zero_nonconn hrefl hsymm (fun Z hZ => zz_zero h hZ Φ) (hpos Y hY Φ hΦ) hc
  · obtain ⟨h1, h2⟩ := jj_bound (hypR hB hE hR h hs he hV0 hY hΦ hf) (subset_refl Y)
    simp only [jY, Complex.ofReal_neg]
    exact ⟨h1.neg, by rw [J_neg]; exact h2⟩
  · have hρ0 : 0 < ρ := by linarith [he.ρ1]
    have h1 : ∀ Y : Finset Blk, bY β ρ Y ≤ 6 * β * (4 / ρ) ^ Y.card := by
      intro Y
      have h2 : (Y.card : ℝ) ≤ 2 ^ Y.card := by exact_mod_cast Y.card.lt_two_pow_self.le
      have h3 : (4 / ρ) ^ Y.card = 2 ^ Y.card * (2 / ρ) ^ Y.card := by
        rw [← mul_pow]; congr 1; ring
      rw [bY, h3, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
      have := he.β_nonneg; positivity
    have he1 : Real.exp 1 ≤ 4 := by
      have h8 := Real.add_one_le_exp (-(1 / 2) : ℝ)
      have h9 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
      have h10 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      have h11 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [h10]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hD1 := one_le_Dg (L := L)
    have h4 : 4 / ρ * Real.exp 1 ≤ 16 / ρ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hρ0.le
    have h5 := sum_conn_le (T := Tch L) (Λ := tl L Om i) (D := 2 * Dg L) hsymm
      (fun x hx => deg_tl h i hx) (ε := 4 / ρ) (by positivity) (by
        refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans ?_
        push_cast
        rw [mul_div_assoc', div_le_one hρ0]
        linarith [he.ρ_ge]) x
    refine (sum_le_sum fun Y _ => h1 Y).trans ?_
    rw [← mul_sum]
    have h6 : 16 / ρ ≤ 1 := by rw [div_le_one hρ0]; linarith [he.ρ_ge]
    have h7 : 0 ≤ 6 * β := by have := he.β_nonneg; positivity
    calc _ ≤ 6 * β * 1 := mul_le_mul_of_nonneg_left (h5.trans (h4.trans h6)) h7
      _ = _ := mul_one _

end Bulk

end

end Flow

end ConformalPhi4
