/-
引理 15.4 的第一半：不在 `Ω_j` 中的块的个数，由原因的个数控制。
-/
import ConformalPhi4.Causes

open Finset MeasureTheory

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

open Tiling ConformalPhi4.Lattice

namespace Alg

/-! ### 实数的和 -/

/-- 第 `j` 层的权（`e`：集合的尺度）。 -/
noncomputable def wj (L : ℝ) (e j : ℕ) : ℝ := (L ^ (j - (e + 1)))⁻¹

lemma geo_down {L : ℝ} (hL : 2 ≤ L) : ∀ n : ℕ, ∑ q ∈ range (n + 1), (L ^ q) ^ 3 ≤ 2 * (L ^ n) ^ 3
  | 0 => by norm_num
  | n + 1 => by
    rw [sum_range_succ]
    have h1 := geo_down hL n
    have h2 : 0 < L ^ n := by positivity
    have h3 : (L ^ (n + 1)) ^ 3 = L ^ 3 * (L ^ n) ^ 3 := by ring
    have h4 : 8 ≤ L ^ 3 := by nlinarith [sq_nonneg (L - 2), sq_nonneg L]
    rw [h3]
    have h5 : 0 < (L ^ n) ^ 3 := by positivity
    nlinarith

lemma geo_up {L : ℝ} (hL : 2 ≤ L) : ∀ n : ℕ, ∑ q ∈ range n, (L ^ q)⁻¹ ≤ 2 := by
  have h : ∀ n : ℕ, ∑ q ∈ range n, (L ^ q)⁻¹ ≤ 2 - ((2 : ℝ) ^ n)⁻¹ * 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : (L ^ n)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hL n)
      have h2 : ((2 : ℝ) ^ (n + 1))⁻¹ * 2 = ((2 : ℝ) ^ n)⁻¹ := by rw [pow_succ, mul_inv]; field_simp
      rw [h2]; linarith
  intro n
  have h1 := h n
  have : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

/-- 对层求和：`≤ 5 L^{3(e-m)}`。 -/
lemma sum_scales {L : ℝ} (hL : 2 ≤ L) {m e J : ℕ} (hm : m ≤ e) :
    ∑ j ∈ Icc m J, wj L e j * (L ^ (e - j)) ^ 3 ≤ 5 * (L ^ (e - m)) ^ 3 := by
  have hL0 : 0 < L := by linarith
  have h0 : ∀ j, 0 ≤ wj L e j * (L ^ (e - j)) ^ 3 := fun j => by unfold wj; positivity
  have h1 : ∑ j ∈ Icc m J, wj L e j * (L ^ (e - j)) ^ 3 ≤
      ∑ j ∈ Icc m e, wj L e j * (L ^ (e - j)) ^ 3 + ∑ j ∈ Ioc e (e + 1 + J), wj L e j * (L ^ (e - j)) ^ 3 := by
    have hsub : Icc m J ⊆ Icc m e ∪ Ioc e (e + 1 + J) := fun j hj => by
      obtain ⟨h2, h3⟩ := mem_Icc.1 hj
      by_cases h4 : j ≤ e
      · exact mem_union_left _ (mem_Icc.2 ⟨h2, h4⟩)
      · exact mem_union_right _ (mem_Ioc.2 ⟨by omega, by omega⟩)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => h0 j).trans (le_of_eq (sum_union ?_))
    exact disjoint_left.2 fun j h2 h3 => by have := (mem_Icc.1 h2).2; have := (mem_Ioc.1 h3).1; omega
  have h2 : ∑ j ∈ Icc m e, wj L e j * (L ^ (e - j)) ^ 3 = ∑ q ∈ range (e - m + 1), (L ^ q) ^ 3 := by
    refine sum_nbij' (fun j => e - j) (fun q => e - q) ?_ ?_ ?_ ?_ ?_
    · intro j hj; have := mem_Icc.1 hj; exact mem_range.2 (by omega)
    · intro q hq; have := mem_range.1 hq; exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro j hj; have := mem_Icc.1 hj; omega
    · intro q hq; have := mem_range.1 hq; omega
    · intro j hj; have := mem_Icc.1 hj
      rw [wj, show j - (e + 1) = 0 by omega, pow_zero, inv_one, one_mul]
  have h3 : ∑ j ∈ Ioc e (e + 1 + J), wj L e j * (L ^ (e - j)) ^ 3 ≤ 1 + 2 := by
    have h4 : Ioc e (e + 1 + J) = insert (e + 1) (Ioc (e + 1) (e + 1 + J)) := by
      ext j; simp only [mem_insert, mem_Ioc]; omega
    rw [h4, sum_insert (by simp)]
    refine add_le_add ?_ ?_
    · rw [wj, show e + 1 - (e + 1) = 0 by omega, show e - (e + 1) = 0 by omega]; norm_num
    · refine le_trans ?_ (geo_up hL (J + 1))
      have h7 : ∑ j ∈ Ioc (e + 1) (e + 1 + J), wj L e j * (L ^ (e - j)) ^ 3 = ∑ q ∈ Ico 1 (J + 1), (L ^ q)⁻¹ := by
        refine sum_nbij' (fun j => j - (e + 1)) (fun q => q + (e + 1)) ?_ ?_ ?_ ?_ ?_
        · intro j hj; have := mem_Ioc.1 hj; exact mem_Ico.2 (by omega)
        · intro q hq; have := mem_Ico.1 hq; exact mem_Ioc.2 (by omega)
        · intro j hj; have := mem_Ioc.1 hj; omega
        · intro q hq; omega
        · intro j hj; have := mem_Ioc.1 hj
          rw [wj, show e - j = 0 by omega, pow_zero, one_pow, mul_one]
      rw [h7]
      exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_range.2 (mem_Ico.1 hq).2) fun q _ _ => by positivity
  rw [h2] at h1
  have h5 := geo_down hL (e - m)
  have h6 : (1 : ℝ) ≤ (L ^ (e - m)) ^ 3 := one_le_pow₀ (one_le_pow₀ (by linarith))
  linarith

/-! ### 格点的个数 -/

/-- 一维：`|q a - y| ≤ d` 的整数 `a` 至多 `2 d/q + 1` 个。 -/
lemma card_line {q d y : ℝ} (hq : 0 < q) (hd : 0 ≤ d) (s : Finset ℤ) (h : ∀ a ∈ s, |q * a - y| ≤ d) :
    (s.card : ℝ) ≤ 2 * d / q + 1 := by
  have h1 : s ⊆ Icc ⌈(y - d) / q⌉ ⌊(y + d) / q⌋ := fun a ha => by
    have h2 := abs_le.1 (h a ha)
    refine mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · rw [div_le_iff₀ hq]; linarith
    · rw [le_div_iff₀ hq]; linarith
  have h2 := card_le_card h1
  rw [Int.card_Icc] at h2
  have h3 : (s.card : ℝ) ≤ ((⌊(y + d) / q⌋ + 1 - ⌈(y - d) / q⌉).toNat : ℝ) := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (((⌊(y + d) / q⌋ + 1 - ⌈(y - d) / q⌉).toNat : ℤ) : ℝ) ≤ 2 * d / q + 1 := by
    rw [Int.toNat_eq_max]
    push_cast
    refine max_le ?_ (by positivity)
    have h5 := Int.floor_le ((y + d) / q)
    have h6 := Int.le_ceil ((y - d) / q)
    have h7 : (y + d) / q - (y - d) / q = 2 * d / q := by field_simp; ring
    linarith
  exact_mod_cast h4

open Classical in
/-- 三维。 -/
lemma card_pos {q d : ℝ} {y : Pt} (hq : 0 < q) (hd : 0 ≤ d) (s : Finset Pos) (h : ∀ a ∈ s, ∀ k, |q * a k - y k| ≤ d) :
    (s.card : ℝ) ≤ (2 * d / q + 1) ^ 3 := by
  have h1 : s ⊆ Fintype.piFinset fun k => s.image fun a => a k := fun a ha =>
    Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ ha
  have h2 := card_le_card h1
  rw [Fintype.card_piFinset] at h2
  have h3 : ∀ k, ((s.image fun a => a k).card : ℝ) ≤ 2 * d / q + 1 := fun k =>
    card_line hq hd _ fun b hb => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hb; exact h a ha k
  calc (s.card : ℝ) ≤ ((∏ k, (s.image fun a => a k).card : ℕ) : ℝ) := by exact_mod_cast h2
    _ = ∏ k, ((s.image fun a => a k).card : ℝ) := by push_cast; rfl
    _ ≤ ∏ _k : Fin 3, (2 * d / q + 1) := prod_le_prod (fun _ _ => by positivity) fun k _ => h3 k
    _ = _ := by simp

/-! ### 计数 -/

open Classical in
section

variable {A : Alg} {T : A.Sta} {S : Strat A.C}

/-- 中心在以 `z` 为中心、半径 `ρ` 的方体中的块。 -/
noncomputable def bxP (L : ℕ) (j : ℕ) (z : Pos) (ρ : ℕ) : Finset Pos :=
  (Fintype.piFinset fun k => Icc (-(|z k| + ρ)) (|z k| + ρ)).filter fun a => ∀ k, |ctr L ⟨j, a⟩ k - z k| ≤ ρ

lemma mem_bxP {L : ℕ} (hL : 0 < L) {j : ℕ} {z : Pos} {ρ : ℕ} {a : Pos} : a ∈ bxP L j z ρ ↔ ∀ k, |ctr L ⟨j, a⟩ k - z k| ≤ ρ := by
  rw [bxP, mem_filter, and_iff_right_iff_imp]
  intro h
  refine Fintype.mem_piFinset.2 fun k => mem_Icc.2 (abs_le.1 ?_)
  have hq0 : (0 : ℤ) < (L : ℤ) ^ j := by positivity
  have hq : (1 : ℤ) ≤ (L : ℤ) ^ j := hq0
  have h1 : |a k| ≤ |ctr L ⟨j, a⟩ k| := by
    simp only [ctr]; rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (L : ℤ) ^ j)]
    nlinarith [abs_nonneg (a k)]
  have h2 := h k
  have h3 := abs_sub_abs_le_abs_sub (ctr L ⟨j, a⟩ k) (z k)
  linarith

/-- 第 `j` 层的坏块。 -/
noncomputable def XB (S : Strat A.C) (σ : A.C → Yc) (z : Pos) (ρ j : ℕ) : Finset Pos :=
  (bxP A.L j z ρ).filter fun a => a ∉ Ωf S σ j

/-- `x(𝖱)`。 -/
noncomputable def xR (S : Strat A.C) (σ : A.C → Yc) (z : Pos) (ρ : ℕ) : ℕ := ∑ j ∈ Icc 1 A.J, (XB S σ z ρ j).card

/-- 在方体中的块。 -/
def InR (L : ℕ) (z : Pos) (ρ : ℕ) (x : Blk) : Prop := ∀ k, |ctr L x k - z k| ≤ ρ

/-- 附近的块数：集合的直径（半宽）`≤ 3 L^e`。 -/
lemma near_card {j e : ℕ} {x : Pt} (s : Finset Pos) (h : ∀ a ∈ s, dist (ct A.L ⟨j, a⟩) x ≤ 120 * (A.L : ℝ) ^ j + 3 * (A.L : ℝ) ^ e) :
    (s.card : ℝ) ≤ 247 ^ 3 * ((A.L : ℝ) ^ (e - j)) ^ 3 := by
  have hL1 : (1 : ℝ) ≤ A.L := by exact_mod_cast A.odd.pos
  have hq : (0 : ℝ) < (A.L : ℝ) ^ j := by positivity
  have h1 := card_pos (y := x) hq (by positivity : 0 ≤ 120 * (A.L : ℝ) ^ j + 3 * (A.L : ℝ) ^ e) s fun a ha k => by
    have h2 := (dist_pi_le_iff (by positivity)).1 (h a ha) k
    rw [Real.dist_eq] at h2
    simpa [ct, ctr] using h2
  have hx : (A.L : ℝ) ^ e ≤ (A.L : ℝ) ^ (e - j) * (A.L : ℝ) ^ j := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have h3 : 2 * (120 * (A.L : ℝ) ^ j + 3 * (A.L : ℝ) ^ e) / (A.L : ℝ) ^ j + 1 ≤ 247 * (A.L : ℝ) ^ (e - j) := by
    have h4 : (1 : ℝ) ≤ (A.L : ℝ) ^ (e - j) := one_le_pow₀ hL1
    have h5 : 2 * (120 * (A.L : ℝ) ^ j + 3 * (A.L : ℝ) ^ e) / (A.L : ℝ) ^ j ≤ 240 + 6 * (A.L : ℝ) ^ (e - j) := by
      rw [div_le_iff₀ hq]; nlinarith
    linarith
  calc (s.card : ℝ) ≤ _ := h1
    _ ≤ (247 * (A.L : ℝ) ^ (e - j)) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
    _ = _ := by ring

/-- 块 `a` 附近的原因。 -/
def Nr (S : Strat A.C) (σ : A.C → Yc) (j : ℕ) (a : Pos) (b : Kau T) : Prop :=
  vd (Ef S σ) σ b ∧ st σ b ≤ j ∧ ∃ x ∈ NS b, dist (ct A.L ⟨j, a⟩) x ≤ 120 * (A.L : ℝ) ^ j

/-- 原因的权。 -/
noncomputable def Wb (j : ℕ) (b : Kau T) : ℝ := if tm b then 1 else Chains.weight A.L (lv b) j

lemma Wb_cell (j : ℕ) (c : A.C) : Wb j (.inl c : Kau T) = ((A.L : ℝ) ^ (j - (c.1.lev + 1)))⁻¹ := if_neg fun h => h

lemma Wb_top (j : ℕ) (Q : {Q // Q ∈ T.Cs}) : Wb j (.inr (.inl Q) : Kau T) = ((A.L : ℝ) ^ (j - (A.J + 1)))⁻¹ := if_neg fun h => h

lemma Wb_amp (j : ℕ) (Q : {Q // Q ∈ A.Qs}) : Wb j (.inr (.inr (.inl Q)) : Kau T) = ((A.L : ℝ) ^ (j - (Q.1.lev + 1)))⁻¹ :=
  if_neg fun h => h

/-- 原因名下的总权。 -/
noncomputable def Tot (S : Strat A.C) (σ : A.C → Yc) (z : Pos) (ρ : ℕ) (b : Kau T) : ℝ :=
  ∑ j ∈ Icc 1 A.J, (((XB S σ z ρ j).filter fun a => Nr S σ j a b).card : ℝ) * Wb j b

lemma Wb_nonneg (j : ℕ) (b : Kau T) : 0 ≤ Wb j b := by
  unfold Wb; split_ifs
  · exact zero_le_one
  · exact Chains.weight_nonneg (by exact_mod_cast A.odd.pos) _ _

theorem xR_le_Tot (hS : S.nxt = A.nxt) (σ : A.C → Yc) (z : Pos) (ρ : ℕ) : (xR S σ z ρ : ℝ) ≤ ∑ b : Kau T, Tot S σ z ρ b := by
  have h1 : ∀ j ∈ Icc 1 A.J, ((XB S σ z ρ j).card : ℝ) ≤ ∑ a ∈ XB S σ z ρ j, ∑ b ∈ univ.filter fun b : Kau T => Nr S σ j a b, Wb j b := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.1 hj
    calc ((XB S σ z ρ j).card : ℝ) = ∑ a ∈ XB S σ z ρ j, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun a ha => by
          have := weight_ge (T := T) hS h1 h2 (mem_filter.1 ha).2
          refine this.trans (le_of_eq (sum_congr (Finset.ext fun b =>
            ⟨fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩, fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩⟩) fun b _ => ?_))
          unfold Wb; congr
  calc (xR S σ z ρ : ℝ) = ∑ j ∈ Icc 1 A.J, ((XB S σ z ρ j).card : ℝ) := by rw [xR]; push_cast; rfl
    _ ≤ ∑ j ∈ Icc 1 A.J, ∑ a ∈ XB S σ z ρ j, ∑ b ∈ univ.filter fun b : Kau T => Nr S σ j a b, Wb j b := sum_le_sum h1
    _ = ∑ j ∈ Icc 1 A.J, ∑ b : Kau T, ∑ a ∈ XB S σ z ρ j, if Nr S σ j a b then Wb j b else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun a _ => by rw [sum_filter]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- 一个非终端原因名下的总权。 -/
lemma Tot_le {σ : A.C → Yc} {z : Pos} {ρ : ℕ} {b : Kau T} {e : ℕ} {x : Pt} (hx : ∀ y ∈ NS b, dist y x ≤ 3 * (A.L : ℝ) ^ e)
    (h1 : 1 ≤ st σ b) (hm : st σ b ≤ e) (hW : ∀ j, Wb j b ≤ wj A.L e j) {p : ℕ} (hp : e ≤ st σ b + p) :
    Tot S σ z ρ b ≤ 5 * 247 ^ 3 * (A.L : ℝ) ^ (3 * p) := by
  have hL1 : (1 : ℝ) ≤ A.L := by exact_mod_cast A.odd.pos
  have hL2 : (2 : ℝ) ≤ A.L := by have := A.large; exact_mod_cast (by omega : 2 ≤ A.L)
  have h2 : ∀ j ∈ Icc 1 A.J, (((XB S σ z ρ j).filter fun a => Nr S σ j a b).card : ℝ) * Wb j b ≤
      if st σ b ≤ j then 247 ^ 3 * (wj A.L e j * ((A.L : ℝ) ^ (e - j)) ^ 3) else 0 := by
    intro j _
    split_ifs with h3
    · have h4 := near_card (A := A) (j := j) (e := e) (x := x) ((XB S σ z ρ j).filter fun a => Nr S σ j a b) fun a ha => by
        obtain ⟨_, _, y, h5, h6⟩ := (mem_filter.1 ha).2
        exact (dist_triangle _ y _).trans (add_le_add h6 (hx y h5))
      have h5 : 0 ≤ wj A.L e j := by unfold wj; positivity
      calc _ ≤ 247 ^ 3 * ((A.L : ℝ) ^ (e - j)) ^ 3 * wj A.L e j := mul_le_mul h4 (hW j) (Wb_nonneg _ _) (by positivity)
        _ = _ := by ring
    · have : (XB S σ z ρ j).filter (fun a => Nr S σ j a b) = ∅ := filter_eq_empty_iff.2 fun a _ h => h3 h.2.1
      rw [this]; simp
  refine (sum_le_sum h2).trans ?_
  rw [← sum_filter, ← mul_sum]
  have h3 : (Icc 1 A.J).filter (fun j => st σ b ≤ j) = Icc (st σ b) A.J := by
    ext j; simp only [mem_filter, mem_Icc]; omega
  rw [h3]
  have h4 := sum_scales hL2 (J := A.J) hm
  have h5 : ((A.L : ℝ) ^ (e - st σ b)) ^ 3 ≤ (A.L : ℝ) ^ (3 * p) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hL1 (by omega)
  nlinarith

lemma Tot_zero {σ : A.C → Yc} {z : Pos} {ρ : ℕ} {b : Kau T} (h : ∀ j ∈ Icc 1 A.J, ∀ a ∈ XB S σ z ρ j, ¬ Nr S σ j a b) :
    Tot S σ z ρ b = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have : (XB S σ z ρ j).filter (fun a => Nr S σ j a b) = ∅ := filter_eq_empty_iff.2 fun a ha => h j hj a ha
  rw [this]; simp

/-- 不正则的胞腔的贡献。 -/
noncomputable def SC (S : Strat A.C) (σ : A.C → Yc) (z : Pos) (ρ : ℕ) : ℝ :=
  ∑ c ∈ (Ef S σ).filter fun c => 1 ≤ A.p c.1 (σ c) ∧ InR A.L z ρ c.1, (A.L : ℝ) ^ (3 * A.p c.1 (σ c))

/-- 不正则的 `L^J`-块的贡献。 -/
noncomputable def ST (T : A.Sta) (z : Pos) (ρ : ℕ) : ℝ :=
  ∑ Q ∈ T.Cs.filter fun Q => 1 ≤ T.pQ Q ∧ InR A.L z ρ Q, (A.L : ℝ) ^ (3 * T.pQ Q)

/-- 幅度坏块。 -/
noncomputable def ABs (S : Strat A.C) (σ : A.C → Yc) (z : Pos) (ρ : ℕ) : Finset Blk :=
  A.Qs.filter fun Q => A.AB (Ef S σ) σ Q ∧ InR A.L z ρ Q

/-- 扩大的半径。 -/
def rp (A : Alg) (ρ : ℕ) : ℕ := ρ + 123 * A.L ^ (A.J + 1)

lemma near_InR {σ : A.C → Yc} {z : Pos} {ρ j : ℕ} (hj : j ≤ A.J) {a : Pos} (ha : a ∈ XB S σ z ρ j) {x : Blk} {y : Pt}
    (h1 : dist (ct A.L ⟨j, a⟩) y ≤ 120 * (A.L : ℝ) ^ j) (h2 : dist y (ct A.L x) ≤ 3 * (A.L : ℝ) ^ (A.J + 1)) :
    InR A.L z (rp A ρ) x := fun k => by
  have hL1 : (1 : ℝ) ≤ A.L := by exact_mod_cast A.odd.pos
  have h3 := (mem_bxP A.odd.pos).1 (mem_filter.1 ha).1 k
  have h4 : |(ctr A.L ⟨j, a⟩ k : ℝ) - z k| ≤ ρ := by exact_mod_cast h3
  have h5 := dist_triangle (ct A.L ⟨j, a⟩) y (ct A.L x)
  have h6 := dist_le_pi_dist (ct A.L ⟨j, a⟩) (ct A.L x) k
  rw [Real.dist_eq] at h6
  simp only [ct] at h6
  have h7 := abs_sub_le (ctr A.L x k : ℝ) (ctr A.L ⟨j, a⟩ k) (z k)
  rw [abs_sub_comm (ctr A.L x k : ℝ) (ctr A.L ⟨j, a⟩ k)] at h7
  have h8 : (A.L : ℝ) ^ j ≤ (A.L : ℝ) ^ (A.J + 1) := pow_le_pow_right₀ hL1 (by omega)
  have h9 : |(ctr A.L x k : ℝ) - z k| ≤ (rp A ρ : ℝ) := by unfold rp; push_cast; linarith
  exact_mod_cast h9

lemma bx_ct {x : Blk} {w : ℤ} {y : Pt} (hy : y ∈ bx A.L x w) (hw : 0 ≤ w) : dist y (ct A.L x) ≤ (w : ℝ) / 2 := by
  have : (0 : ℝ) ≤ w := by exact_mod_cast hw
  refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
  rw [Real.dist_eq]; linarith [hy k]

/-- `D` 名下的总权。 -/
lemma Tot_D {σ : A.C → Yc} {z : Pos} {ρ : ℕ} {d₀ : Pos} {δ : ℕ} (hD : ∀ d ∈ T.D, ∀ k, |d k - d₀ k| ≤ δ) :
    Tot S σ z ρ (.inr (.inr (.inr true)) : Kau T) ≤ 4 * 247 ^ 3 * (A.J + (δ : ℝ) ^ 3) := by
  have hL2 : (2 : ℝ) ≤ A.L := by have := A.large; exact_mod_cast (by omega : 2 ≤ A.L)
  have h1 : ∀ j ∈ Icc 1 A.J, (((XB S σ z ρ j).filter fun a => Nr S σ j a (.inr (.inr (.inr true)) : Kau T)).card : ℝ) *
      Wb j (.inr (.inr (.inr true)) : Kau T) ≤ 4 * 247 ^ 3 + 32 * (δ : ℝ) ^ 3 * ((A.L : ℝ) ^ j)⁻¹ := by
    intro j _
    have hq : (0 : ℝ) < (A.L : ℝ) ^ j := by positivity
    have hq1 : (1 : ℝ) ≤ (A.L : ℝ) ^ j := one_le_pow₀ (by linarith)
    have hW : Wb j (.inr (.inr (.inr true)) : Kau T) = 1 := if_pos trivial
    rw [hW, mul_one]
    have h2 := card_pos (y := ct A.L ⟨0, d₀⟩) hq (by positivity : (0 : ℝ) ≤ 120 * (A.L : ℝ) ^ j + (1 + δ))
      ((XB S σ z ρ j).filter fun a => Nr S σ j a (.inr (.inr (.inr true)) : Kau T)) fun a ha k => by
        obtain ⟨_, _, y, ⟨d, hd, h5⟩, h6⟩ := (mem_filter.1 ha).2
        have h7 := bx_ct (A := A) h5 zero_le_one
        have h8 : dist (ct A.L ⟨0, d⟩) (ct A.L ⟨0, d₀⟩) ≤ (δ : ℝ) := by
          have := ct_dist (A := A) (x := ⟨0, d⟩) (y := ⟨0, d₀⟩) (d := δ) (by positivity) fun k => by simpa [ctr] using hD d hd k
          exact_mod_cast this
        have h9 := (dist_triangle (ct A.L ⟨j, a⟩) y _).trans (add_le_add h6 ((dist_triangle y _ _).trans (add_le_add h7 h8)))
        have h10 := (dist_le_pi_dist (ct A.L ⟨j, a⟩) (ct A.L ⟨0, d₀⟩) k).trans h9
        rw [Real.dist_eq] at h10
        simp only [ct, ctr] at h10 ⊢
        push_cast at h10 ⊢
        linarith
    refine h2.trans ?_
    set u : ℝ := (δ : ℝ) * ((A.L : ℝ) ^ j)⁻¹ with hu
    have hu0 : 0 ≤ u := by positivity
    have h3 : 2 * (120 * (A.L : ℝ) ^ j + (1 + δ)) / (A.L : ℝ) ^ j + 1 ≤ 243 + 2 * u := by
      have : 2 * (120 * (A.L : ℝ) ^ j + (1 + δ)) / (A.L : ℝ) ^ j = 240 + 2 * ((A.L : ℝ) ^ j)⁻¹ + 2 * u := by
        rw [hu]; field_simp; ring
      rw [this]
      have : ((A.L : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
      linarith
    have h4 : u ^ 3 ≤ (δ : ℝ) ^ 3 * ((A.L : ℝ) ^ j)⁻¹ := by
      rw [hu, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h5 : ((A.L : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
      have h6 : (0 : ℝ) < ((A.L : ℝ) ^ j)⁻¹ := by positivity
      nlinarith [mul_le_mul h5 h5 h6.le zero_le_one]
    calc _ ≤ (243 + 2 * u) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
      _ ≤ 4 * 247 ^ 3 + 32 * u ^ 3 := by nlinarith [mul_nonneg (by positivity : 0 ≤ 243 + 2 * u) (sq_nonneg (243 - 2 * u))]
      _ ≤ _ := by linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum]
  have h2 : ∑ j ∈ Icc 1 A.J, ((A.L : ℝ) ^ j)⁻¹ ≤ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun q hq => mem_range.2 ?_) fun q _ _ => by positivity) (geo_up hL2 (A.J + 1))
    have := (mem_Icc.1 hq).2; omega
  have h3 : (0 : ℝ) ≤ (δ : ℝ) ^ 3 := by positivity
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  nlinarith

/-- **引理 15.4 的第一半。** -/
theorem count1 (hS : S.nxt = A.nxt) (σ : A.C → Yc) (z : Pos) (ρ : ℕ) {d₀ : Pos} {δ : ℕ} (hD : ∀ d ∈ T.D, ∀ k, |d k - d₀ k| ≤ δ)
    (hout : ∀ k, 2 * ((|z k| + rp A ρ : ℤ)) ≤ T.ρ₀) :
    (xR S σ z ρ : ℝ) ≤ 5 * 247 ^ 3 * (SC S σ z (rp A ρ) + ST T z (rp A ρ) + (ABs S σ z (rp A ρ)).card) +
      if T.D = ∅ then 0 else 4 * 247 ^ 3 * (A.J + (δ : ℝ) ^ 3) := by
  have hL1 : (1 : ℝ) ≤ A.L := by exact_mod_cast A.odd.pos
  have hs : ∀ (x : Blk), 0 ≤ (4 * A.L + 1) * side A.L x := fun x => by have := side_pos A.odd.pos x; positivity
  have hd1 : ∀ (x : Blk), (((4 * A.L + 1) * side A.L x : ℤ) : ℝ) / 2 ≤ 3 * (A.L : ℝ) ^ (x.lev + 1) := fun x => by
    simp only [side]; push_cast; rw [pow_succ]
    have : (0 : ℝ) < (A.L : ℝ) ^ x.lev := by positivity
    nlinarith
  have hup : ∀ i ≤ A.J, (A.L : ℝ) ^ (i + 1) ≤ (A.L : ℝ) ^ (A.J + 1) := fun i hi => pow_le_pow_right₀ hL1 (by omega)
  refine (xR_le_Tot (T := T) hS σ z ρ).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  have k1 : ∑ c : A.C, Tot S σ z ρ (.inl c : Kau T) ≤ 5 * 247 ^ 3 * SC S σ z (rp A ρ) := by
    rw [SC, mul_sum, ← sum_subset (subset_univ _) (f := fun c => Tot S σ z ρ (.inl c : Kau T))]
    · refine sum_le_sum fun c hc => ?_
      have hc2 := (mem_filter.1 hc).2.1
      refine Tot_le (T := T) (e := c.1.lev + 1) (x := ct A.L c.1) (fun y hy => (bx_ct hy (hs _)).trans (hd1 _))
        (le_max_left _ _) (by simp only [st, m]; omega) (fun j => ?_) (by simp only [st, m]; omega)
      rw [Wb_cell, wj]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
    · intro c _ hc
      refine Tot_zero fun j hj a ha hN => hc (mem_filter.2 ⟨hN.1.1, hN.1.2, ?_⟩)
      obtain ⟨_, _, y, h1, h2⟩ := hN
      exact near_InR (mem_Icc.1 hj).2 ha h2 (((bx_ct h1 (hs _)).trans (hd1 _)).trans
        (mul_le_mul_of_nonneg_left (hup _ (A.Cl_lev _ c.2)) (by norm_num)))
  have k2 : ∑ Q : {Q // Q ∈ T.Cs}, Tot S σ z ρ (.inr (.inl Q) : Kau T) ≤ 5 * 247 ^ 3 * ST T z (rp A ρ) := by
    rw [ST, mul_sum, sum_filter, ← sum_coe_sort T.Cs]
    refine sum_le_sum fun Q _ => ?_
    split_ifs with h
    · refine Tot_le (T := T) (e := A.J + 1) (x := ct A.L Q.1) (fun y hy => (bx_ct hy (hs _)).trans ?_)
        (le_max_left _ _) (by simp only [st]; omega) (fun j => ?_) (by simp only [st]; omega)
      · have := hd1 Q.1; rwa [T.Cs_lev _ Q.2] at this
      · rw [Wb_top, wj]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
    · refine le_of_eq (Tot_zero fun j hj a ha hN => h ⟨hN.1, ?_⟩)
      obtain ⟨_, _, y, h1, h2⟩ := hN
      refine near_InR (mem_Icc.1 hj).2 ha h2 ((bx_ct h1 (hs _)).trans ?_)
      have := hd1 Q.1; rwa [T.Cs_lev _ Q.2] at this
  have k3 : ∑ Q : {Q // Q ∈ A.Qs}, Tot S σ z ρ (.inr (.inr (.inl Q)) : Kau T) ≤ 5 * 247 ^ 3 * (ABs S σ z (rp A ρ)).card := by
    have e1 : ((ABs S σ z (rp A ρ)).card : ℝ) = ∑ Q ∈ A.Qs, if A.AB (Ef S σ) σ Q ∧ InR A.L z (rp A ρ) Q then (1 : ℝ) else 0 := by
      rw [ABs, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [e1, mul_sum, ← sum_coe_sort A.Qs]
    refine sum_le_sum fun Q _ => ?_
    have hsQ : ((side A.L Q.1 : ℤ) : ℝ) / 2 ≤ 3 * (A.L : ℝ) ^ Q.1.lev := by
      simp only [side]; push_cast
      have : (0 : ℝ) < (A.L : ℝ) ^ Q.1.lev := by positivity
      linarith
    split_ifs with h
    · have := Tot_le (S := S) (T := T) (σ := σ) (z := z) (ρ := ρ) (b := .inr (.inr (.inl Q))) (e := Q.1.lev) (x := ct A.L Q.1) (p := 0)
        (fun y hy => (bx_ct hy (side_pos A.odd.pos _).le).trans hsQ)
        (A.Qs_lev _ Q.2) le_rfl (fun j => by rw [Wb_amp, wj]) le_rfl
      simpa using this
    · rw [mul_zero]
      refine le_of_eq (Tot_zero fun j hj a ha hN => h ⟨hN.1, ?_⟩)
      obtain ⟨_, _, y, h1, h2⟩ := hN
      refine near_InR (mem_Icc.1 hj).2 ha h2 (((bx_ct h1 (side_pos A.odd.pos _).le).trans hsQ).trans ?_)
      have := A.Cl_lev _ (T.Qs_cell _ Q.2)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num)
  have k4 : Tot S σ z ρ (.inr (.inr (.inr true)) : Kau T) ≤ if T.D = ∅ then 0 else 4 * 247 ^ 3 * (A.J + (δ : ℝ) ^ 3) := by
    split_ifs with h
    · refine le_of_eq (Tot_zero fun j _ a _ hN => ?_)
      obtain ⟨_, _, y, ⟨d, hd, _⟩, _⟩ := hN
      rw [h] at hd; exact absurd hd (Finset.notMem_empty _)
    · exact Tot_D hD
  have k5 : Tot S σ z ρ (.inr (.inr (.inr false)) : Kau T) = 0 := by
    refine Tot_zero fun j hj a ha hN => ?_
    obtain ⟨_, _, y, ⟨k, hk⟩, h2⟩ := hN
    have h3 := (mem_bxP A.odd.pos).1 (mem_filter.1 ha).1 k
    have h4 : |(ctr A.L ⟨j, a⟩ k : ℝ) - z k| ≤ ρ := by exact_mod_cast h3
    have h5 := (dist_le_pi_dist (ct A.L ⟨j, a⟩) y k).trans h2
    rw [Real.dist_eq] at h5; simp only [ct] at h5
    have h6 : 2 * (|(z k : ℝ)| + (ρ + 123 * (A.L : ℝ) ^ (A.J + 1))) ≤ T.ρ₀ := by
      have := hout k; unfold rp at this; exact_mod_cast this
    have h7 : (A.L : ℝ) ^ j ≤ (A.L : ℝ) ^ (A.J + 1) := pow_le_pow_right₀ hL1 (by have := (mem_Icc.1 hj).2; omega)
    have h8 : (0 : ℝ) < (A.L : ℝ) ^ (A.J + 1) := by positivity
    have h9 : |y k| ≤ |(z k : ℝ)| + (ρ + 120 * (A.L : ℝ) ^ j) := by
      have e : y k = z k + ((ctr A.L ⟨j, a⟩ k : ℝ) - z k) - ((ctr A.L ⟨j, a⟩ k : ℝ) - y k) := by ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith
    linarith
  rw [k5]
  linarith

end

end Alg

end Reveal

end ConformalPhi4
