/-
§15.3：原因、前因链与计数（引理 15.4 的第一半）。

`Sta`：与胞腔无关的坏块的来源：最粗的场不正则的 `L^J`-块、`D`、`𝖰` 之外。
原因 `Kau`：不正则的胞腔、不正则的 `L^J`-块、幅度坏块、`D`、`𝖰` 之外。
-/
import ConformalPhi4.RevealAlg
import ConformalPhi4.Chains
import Mathlib.Topology.MetricSpace.Pseudo.Pi

open Finset MeasureTheory

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

open Tiling ConformalPhi4.Lattice

namespace Alg

open Classical in
section

/-- 与胞腔无关的坏块的来源。 -/
structure Sta (A : Alg) where
  Cs : Finset Blk
  Cs_lev : ∀ Q ∈ Cs, Q.lev = A.J
  pQ : Blk → ℕ
  D : Finset Pos
  /-- `𝖰 = {2 |x| ≤ ρ₀}` -/
  ρ₀ : ℤ
  sb_iff : ∀ j a, A.sb j a ↔ (∃ Q ∈ Cs, 1 ≤ pQ Q ∧ max 1 (A.J + 1 - pQ Q) ≤ j ∧ A.NN Q ⟨j, a⟩) ∨
    (1 ≤ j ∧ ∃ d ∈ D, Tch A.L ⟨0, d⟩ ⟨j, a⟩) ∨ (1 ≤ j ∧ ∃ k, ρ₀ < 2 * |ctr A.L ⟨j, a⟩ k| + side A.L ⟨j, a⟩)
  Bx_big : ∀ a, a ∉ A.Bx → ∃ k, ρ₀ < 2 * |a k|
  Qs_cell : ∀ Q ∈ A.Qs, Q ∈ A.Cl

variable {A : Alg} (T : A.Sta)

/-- 原因的类型。 -/
abbrev Kau := A.C ⊕ {Q // Q ∈ T.Cs} ⊕ {Q // Q ∈ A.Qs} ⊕ Bool

/-- 点。 -/
abbrev Pt := Fin 3 → ℝ

/-- 中心。 -/
def ct (L : ℕ) (x : Blk) : Pt := fun k => (ctr L x k : ℝ)

/-- 以 `x` 的中心为中心、边长 `w` 的闭方体。 -/
def bx (L : ℕ) (x : Blk) (w : ℤ) : Set Pt := {y | ∀ k, 2 * |y k - ct L x k| ≤ (w : ℝ)}

variable {T}

/-- 集合 `N_a`。 -/
def NS : Kau T → Set Pt
  | .inl c => bx A.L c.1 ((4 * A.L + 1) * side A.L c.1)
  | .inr (.inl Q) => bx A.L Q.1 ((4 * A.L + 1) * side A.L Q.1)
  | .inr (.inr (.inl Q)) => bx A.L Q.1 (side A.L Q.1)
  | .inr (.inr (.inr true)) => {y | ∃ d ∈ T.D, y ∈ bx A.L ⟨0, d⟩ 1}
  | .inr (.inr (.inr false)) => {y | ∃ k, (T.ρ₀ : ℝ) < 2 * |y k|}

/-- 层 `i_a`。 -/
def lv : Kau T → ℕ
  | .inl c => c.1.lev
  | .inr (.inl _) => A.J
  | .inr (.inr (.inl Q)) => Q.1.lev
  | .inr (.inr (.inr _)) => 0

/-- 起点 `m_a`。 -/
def st (σ : A.C → Yc) : Kau T → ℕ
  | .inl c => A.m c (σ c)
  | .inr (.inl Q) => max 1 (A.J + 1 - T.pQ Q.1)
  | .inr (.inr (.inl Q)) => Q.1.lev
  | .inr (.inr (.inr _)) => 1

/-- 确实是原因（相对于已揭示的 `E`）。 -/
def vd (E : Finset A.C) (σ : A.C → Yc) : Kau T → Prop
  | .inl c => c ∈ E ∧ 1 ≤ A.p c.1 (σ c)
  | .inr (.inl Q) => 1 ≤ T.pQ Q.1
  | .inr (.inr (.inl Q)) => A.AB E σ Q.1
  | .inr (.inr (.inr _)) => True

/-- 终端原因。 -/
def tm : Kau T → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

/-! ### 坏块附近有原因 -/

lemma ct_mem {x : Blk} {w : ℤ} (hw : 0 ≤ w) : ct A.L x ∈ bx A.L x w := fun k => by
  simp only [sub_self, abs_zero, mul_zero]; exact_mod_cast hw

/-- 方体 `N(x, w)` 与块 `y` 相遇，则其中有一点与 `y` 的中心的距离 `≤ side y / 2`。 -/
lemma bx_near {x y : Blk} {w : ℤ} (hw : 0 ≤ w) (h : ∀ k, 2 * |ctr A.L x k - ctr A.L y k| ≤ w + side A.L y) :
    ∃ z ∈ bx A.L x w, dist (ct A.L y) z ≤ (side A.L y : ℝ) / 2 := by
  have hs : (0 : ℝ) ≤ side A.L y := by exact_mod_cast (side_pos A.odd.pos y).le
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have h1 : ∀ k, 2 * |ct A.L x k - ct A.L y k| ≤ (w : ℝ) + side A.L y := fun k => by
    have := h k; simp only [ct]; exact_mod_cast this
  refine ⟨fun k => max (ct A.L x k - w / 2) (min (ct A.L x k + w / 2) (ct A.L y k)), fun k => ?_,
    (dist_pi_le_iff (by positivity)).2 fun k => ?_⟩
  · have : |max (ct A.L x k - w / 2) (min (ct A.L x k + w / 2) (ct A.L y k)) - ct A.L x k| ≤ (w : ℝ) / 2 := by
      rw [abs_le]
      constructor
      · linarith [le_max_left (ct A.L x k - w / 2) (min (ct A.L x k + w / 2) (ct A.L y k))]
      · have := max_le (by linarith : ct A.L x k - w / 2 ≤ ct A.L x k + w / 2) (min_le_left (ct A.L x k + w / 2) (ct A.L y k))
        linarith
    linarith
  · rw [Real.dist_eq]
    have h2 := abs_le.1 (show |ct A.L x k - ct A.L y k| ≤ ((w : ℝ) + side A.L y) / 2 by linarith [h1 k])
    rw [abs_le]
    rcases le_total (ct A.L x k + w / 2) (ct A.L y k) with h3 | h3
    · rw [min_eq_left h3, max_eq_right (by linarith)]; constructor <;> linarith
    · rw [min_eq_right h3]
      rcases le_total (ct A.L x k - w / 2) (ct A.L y k) with h4 | h4
      · rw [max_eq_right h4, sub_self]; constructor <;> linarith
      · rw [max_eq_left h4]; constructor <;> linarith

lemma ct_dist {x y : Blk} {d : ℤ} (hd : 0 ≤ d) (h : ∀ k, |ctr A.L x k - ctr A.L y k| ≤ d) : dist (ct A.L x) (ct A.L y) ≤ d := by
  refine (dist_pi_le_iff (by exact_mod_cast hd)).2 fun k => ?_
  rw [Real.dist_eq]; simp only [ct]; exact_mod_cast h k

/-- 坏块 `(j', a')` 的中心附近有一个原因，它的起点 `≤ j'`。 -/
lemma bad_cause {E : Finset A.C} {σ : A.C → Yc} {j : ℕ} {a : Pos} (h : if j = 0 then a ∉ A.Bx else A.bad E σ j a) :
    ∃ b : Kau T, vd E σ b ∧ st σ b ≤ max 1 j ∧ ∃ z ∈ NS b, dist (ct A.L ⟨j, a⟩) z ≤ (side A.L ⟨j, a⟩ : ℝ) / 2 := by
  have hs := side_pos A.odd.pos (⟨j, a⟩ : Blk)
  have hsr : (0 : ℝ) < side A.L ⟨j, a⟩ := by exact_mod_cast hs
  have hout : (∃ k, T.ρ₀ < 2 * |ctr A.L ⟨j, a⟩ k| + side A.L ⟨j, a⟩) → ∃ b : Kau T, vd E σ b ∧ st σ b ≤ max 1 j ∧
      ∃ z ∈ NS b, dist (ct A.L ⟨j, a⟩) z ≤ (side A.L ⟨j, a⟩ : ℝ) / 2 := by
    rintro ⟨k, hk⟩
    have hk' : (T.ρ₀ : ℝ) < 2 * |ct A.L ⟨j, a⟩ k| + side A.L ⟨j, a⟩ := by simp only [ct]; exact_mod_cast hk
    refine ⟨.inr (.inr (.inr false)), trivial, le_max_left _ _, Function.update (ct A.L ⟨j, a⟩) k
      (ct A.L ⟨j, a⟩ k + if 0 ≤ ct A.L ⟨j, a⟩ k then (side A.L ⟨j, a⟩ : ℝ) / 2 else -((side A.L ⟨j, a⟩ : ℝ) / 2)), ⟨k, ?_⟩, ?_⟩
    · rw [Function.update_self]
      split_ifs with h1
      · rw [abs_of_nonneg h1] at hk'; rw [abs_of_nonneg (by linarith)]; linarith
      · push Not at h1; rw [abs_of_neg h1] at hk'; rw [abs_of_neg (by linarith)]; linarith
    · refine (dist_pi_le_iff (by positivity)).2 fun l => ?_
      by_cases hl : l = k
      · subst hl; rw [Function.update_self, Real.dist_eq]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      · rw [Function.update_of_ne hl, dist_self]; positivity
  split_ifs at h with hj
  · subst hj
    refine hout ?_
    obtain ⟨k, hk⟩ := T.Bx_big a h
    exact ⟨k, by simp only [ctr, side, pow_zero, one_mul]; linarith⟩
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj
    rcases h with h1 | ⟨c, hc, h1, h2, h3⟩ | ⟨Q, h1, h2, h3⟩
    · rcases (T.sb_iff j a).1 h1 with ⟨Q, hQ, h2, h3, h4⟩ | ⟨_, d, hd, h2⟩ | ⟨_, h2⟩
      · obtain ⟨z, h5, h6⟩ := bx_near (A := A) (x := Q) (y := ⟨j, a⟩) (w := (4 * A.L + 1) * side A.L Q)
          (by have := side_pos A.odd.pos Q; positivity) h4
        exact ⟨.inr (.inl ⟨Q, hQ⟩), h2, h3.trans (le_max_right _ _), z, h5, h6⟩
      · obtain ⟨z, h5, h6⟩ := bx_near (A := A) (x := ⟨0, d⟩) (y := ⟨j, a⟩) (w := 1) zero_le_one fun k => by
          have := h2 k; simpa [side] using this
        exact ⟨.inr (.inr (.inr true)), trivial, le_max_left _ _, z, ⟨d, hd, h5⟩, h6⟩
      · exact hout h2
    · obtain ⟨z, h5, h6⟩ := bx_near (A := A) (x := c.1) (y := ⟨j, a⟩) (w := (4 * A.L + 1) * side A.L c.1)
        (by have := side_pos A.odd.pos c.1; positivity) h3
      exact ⟨.inl c, ⟨hc, h1⟩, h2.trans (le_max_right _ _), z, h5, h6⟩
    · refine ⟨.inr (.inr (.inl ⟨Q, h1.1⟩)), h1, h2.trans (le_max_right _ _), ct A.L Q,
        ct_mem (side_pos A.odd.pos Q).le, ?_⟩
      refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
      have h4 := h3 k
      have h5 := side_pos A.odd.pos Q
      rw [Real.dist_eq, abs_sub_comm]
      have h6 : 2 * |ct A.L Q k - ct A.L ⟨j, a⟩ k| ≤ (side A.L ⟨j, a⟩ : ℝ) - side A.L Q := by simp only [ct]; exact_mod_cast h4
      have h7 : (0 : ℝ) < side A.L Q := by exact_mod_cast h5
      linarith

/-- 不在 `Ω_j` 中的块附近有原因。 -/
lemma near_cause {E : Finset A.C} {σ : A.C → Yc} {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ A.J) {a : Pos} (h : a ∉ A.Ω E σ j) :
    ∃ b : Kau T, vd E σ b ∧ st σ b ≤ j ∧ ∃ z ∈ NS b, dist (ct A.L ⟨j, a⟩) z ≤ 12 * (A.L : ℝ) ^ j := by
  obtain ⟨j', h1, a', h2, h3⟩ := near_bad A.large j hj a h
  obtain ⟨b, h4, h5, z, h6, h7⟩ := bad_cause (T := T) h2
  refine ⟨b, h4, h5.trans (max_le hj1 h1), z, h6, ?_⟩
  have hL1 : (1 : ℝ) ≤ A.L := by exact_mod_cast A.odd.pos
  have h8 := ct_dist (A := A) (x := ⟨j, a⟩) (y := ⟨j', a'⟩) (d := 11 * (A.L : ℤ) ^ j) (by positivity) h3
  have h9 := dist_triangle (ct A.L ⟨j, a⟩) (ct A.L ⟨j', a'⟩) z
  have h10 : (side A.L ⟨j', a'⟩ : ℝ) ≤ (A.L : ℝ) ^ j := by
    simp only [side]; push_cast; exact pow_le_pow_right₀ hL1 h1
  push_cast at h8
  have : (0 : ℝ) < (A.L : ℝ) ^ j := by positivity
  linarith

/-! ### 前因链 -/

variable {S : Strat A.C}

/-- 出现的时间。 -/
noncomputable def tim (S : Strat A.C) (σ : A.C → Yc) : Kau T → ℕ
  | .inl c => 2 * (pre S σ c).card + 2
  | .inr (.inl _) => 0
  | .inr (.inr (.inl Q)) => 2 * (univ.filter fun c : A.C => Q.1.lev ≤ c.1.lev ∧ A.Infl c.1 Q.1).sup (fun c => (pre S σ c).card) + 3
  | .inr (.inr (.inr _)) => 0

/-- 胞腔 `c` 揭示时已有的原因，时间更早。 -/
lemma tim_lt {σ : A.C → Yc} {c : A.C} (hc : c ∈ Ef S σ) {b : Kau T} (hb : vd (pre S σ c) σ b) :
    tim S σ b < 2 * (pre S σ c).card + 2 := by
  have key : ∀ d ∈ pre S σ c, (pre S σ d).card < (pre S σ c).card := fun d hd => by
    have hd' : d ∈ Ef S σ := pre_sub c hd
    obtain ⟨h1, _⟩ := preA_chain (S := S) (σ := σ) (c := c) (d := d) (Fintype.card A.C) ∅ (Finset.notMem_empty _)
      (Finset.notMem_empty _) hc hd' hd
    obtain ⟨_, h3, _⟩ := preA_new (S := S) (σ := σ) (Fintype.card A.C) ∅ hd' (Finset.notMem_empty _)
    exact card_lt_card ⟨h1, fun h => h3 (h hd)⟩
  rcases b with d | Q | Q | b
  · have := key d hb.1
    simp only [tim]; omega
  · simp only [tim]; omega
  · obtain ⟨_, _, h2, _⟩ := hb
    simp only [tim]
    rcases (univ.filter fun d : A.C => Q.1.lev ≤ d.1.lev ∧ A.Infl d.1 Q.1).eq_empty_or_nonempty with h3 | h3
    · -- 至少 `Q` 上方的胞腔影响 `Q`
      exfalso
      have h4 : (⟨Q.1, T.Qs_cell _ Q.2⟩ : A.C) ∈ univ.filter fun d : A.C => Q.1.lev ≤ d.1.lev ∧ A.Infl d.1 Q.1 := by
        refine mem_filter.2 ⟨mem_univ _, le_rfl, fun k => ?_⟩
        have := side_pos A.odd.pos Q.1
        simp only [sub_self, abs_zero, mul_zero]; positivity
      rw [h3] at h4; exact absurd h4 (Finset.notMem_empty _)
    · have h4 : (univ.filter fun d : A.C => Q.1.lev ≤ d.1.lev ∧ A.Infl d.1 Q.1).sup (fun d => (pre S σ d).card) <
          (pre S σ c).card := by
        obtain ⟨d, hd⟩ := h3
        have h5 := (mem_filter.1 hd).2
        refine (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (key d (h2 d h5.1 h5.2).1))).2 fun e he => ?_
        have h6 := (mem_filter.1 he).2
        exact key e (h2 e h6.1 h6.2).1
      omega
  · simp only [tim]; omega

lemma vd_mono {E E' : Finset A.C} (h : E ⊆ E') {σ : A.C → Yc} {b : Kau T} (hb : vd E σ b) : vd E' σ b := by
  rcases b with d | Q | Q | b
  · exact ⟨h hb.1, hb.2⟩
  · exact hb
  · exact AB_mono h hb
  · trivial

variable (hS : S.nxt = A.nxt) {σ : A.C → Yc}

include hS

/-- 外露的胞腔附近，它揭示以前就有原因。 -/
lemma cell_pred {c : A.C} (hc : c ∈ Ef S σ) (hJ : c.1.lev < A.J) : ∃ b : Kau T, vd (Ef S σ) σ b ∧ st σ b ≤ c.1.lev + 1 ∧
    tim S σ b < 2 * (pre S σ c).card + 2 ∧ ∃ z ∈ NS b, dist (ct A.L c.1) z ≤ 13 * (A.L : ℝ) ^ (c.1.lev + 1) := by
  obtain ⟨_, ⟨b, h1, h2⟩, _⟩ := pre_spec hS hc
  obtain ⟨k, h3, h4, z, h5, h6⟩ := near_cause (T := T) (by omega) (by omega) h2
  refine ⟨k, vd_mono (pre_sub c) h3, h4, tim_lt hc h3, z, h5, ?_⟩
  have hLr : (0 : ℝ) < A.L := by exact_mod_cast A.odd.pos
  have hq : (0 : ℤ) < (A.L : ℤ) ^ c.1.lev := side_pos A.odd.pos c.1
  have h7 : ∀ k, |ctr A.L c.1 k - ctr A.L ⟨c.1.lev + 1, par A.L b⟩ k| ≤ (A.L : ℤ) ^ (c.1.lev + 1) := fun k => by
    have u1 : 2 * |ctr A.L ⟨c.1.lev, b⟩ k - ctr A.L ⟨c.1.lev + 1, par A.L b⟩ k| ≤ (A.L : ℤ) ^ (c.1.lev + 1) := by
      have h10 := sub_up A.odd (⟨c.1.lev, b⟩ : Blk) k
      have h11 := side_pos A.odd.pos (⟨c.1.lev, b⟩ : Blk)
      simp only [up, side] at h10 h11 ⊢
      linarith
    have h11 : (2 * A.r + 4 : ℤ) ≤ A.L := by exact_mod_cast A.r_le
    have u3 : 2 * |ctr A.L ⟨c.1.lev, b⟩ k - ctr A.L c.1 k| ≤ (A.L : ℤ) ^ (c.1.lev + 1) := by
      have : ctr A.L ⟨c.1.lev, b⟩ k - ctr A.L c.1 k = (A.L : ℤ) ^ c.1.lev * (b k - c.1.pos k) := by simp only [ctr]; ring
      rw [this, abs_mul, abs_of_pos hq, pow_succ]
      have h10 := h1 k
      nlinarith
    have t1 := abs_sub_le (ctr A.L c.1 k) (ctr A.L ⟨c.1.lev, b⟩ k) (ctr A.L ⟨c.1.lev + 1, par A.L b⟩ k)
    rw [abs_sub_comm (ctr A.L c.1 k) (ctr A.L ⟨c.1.lev, b⟩ k)] at t1
    linarith
  have h8 := ct_dist (A := A) (x := c.1) (y := ⟨c.1.lev + 1, par A.L b⟩) (d := (A.L : ℤ) ^ (c.1.lev + 1)) (by positivity) h7
  push_cast at h8
  have h9 := dist_triangle (ct A.L c.1) (ct A.L ⟨c.1.lev + 1, par A.L b⟩) z
  linarith

omit hS in
lemma bx_diam {x : Blk} {w : ℤ} (hw : 0 ≤ w) {y z : Pt} (hy : y ∈ bx A.L x w) (hz : z ∈ bx A.L x w) : dist y z ≤ w := by
  refine (dist_pi_le_iff (by exact_mod_cast hw)).2 fun k => ?_
  have h1 := hy k; have h2 := hz k
  have h3 := abs_sub_le (y k) (ct A.L x k) (z k)
  rw [abs_sub_comm (ct A.L x k)] at h3
  rw [Real.dist_eq]; linarith

/-- **(15.9)**：不在 `Ω_j` 中的块，附近的（起点 `≤ j` 的）原因的权之和 `≥ 1`。 -/
theorem weight_ge {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ A.J) {a : Pos} (h : a ∉ Ωf S σ j) :
    1 ≤ ∑ b ∈ univ.filter fun b : Kau T => vd (Ef S σ) σ b ∧ st σ b ≤ j ∧ ∃ x ∈ NS b, dist (ct A.L ⟨j, a⟩) x ≤ 120 * (A.L : ℝ) ^ j,
      if tm b then 1 else Chains.weight A.L (lv b) j := by
  have hL1 : (1 : ℝ) ≤ A.L := by exact_mod_cast A.odd.pos
  -- 只取起点不超过 `j` 的原因
  let P : Kau T → Prop := fun b => vd (Ef S σ) σ b ∧ st σ b ≤ j
  have hd1 : ∀ (x : Blk), (((4 * A.L + 1) * side A.L x : ℤ) : ℝ) ≤ 5 * (A.L : ℝ) ^ (x.lev + 1) := fun x => by
    simp only [side]; push_cast; rw [pow_succ]
    have : (0 : ℝ) < (A.L : ℝ) ^ x.lev := by positivity
    nlinarith
  have hd2 : ∀ (x : Blk), 0 ≤ (4 * A.L + 1) * side A.L x := fun x => by have := side_pos A.odd.pos x; positivity
  obtain ⟨b₀, w1, w2, z₀, w3, w4⟩ := near_cause (T := T) hj1 hj h
  have hz₀ : dist (ct A.L ⟨j, a⟩) z₀ ≤ 3 * 10 * (A.L : ℝ) ^ j := by
    have : (0 : ℝ) < (A.L : ℝ) ^ j := by positivity
    linarith
  have key := Chains.one_le_sum_weight (X := Pt) (A := {b // P b}) (L := A.L) (n := 10) hL1 (by norm_num)
    (fun b => NS b.1) (fun b => lv b.1) (fun b => tim S σ b.1) (fun b => tm b.1) (j := j) ?_ ?_ (ct A.L ⟨j, a⟩)
    (univ.filter fun b => ∃ x ∈ NS b.1, dist (ct A.L ⟨j, a⟩) x ≤ 12 * 10 * (A.L : ℝ) ^ j) (fun b => by simp)
    (a₀ := ⟨b₀, w1, w2⟩) ⟨z₀, w3, hz₀⟩
  · refine key.trans (le_of_eq (Finset.sum_nbij (fun b => b.1) (fun b hb => ?_) (fun b _ c _ hbc => Subtype.ext hbc)
      (fun b hb => ?_) fun b _ => rfl))
    · have := (mem_filter.1 hb).2
      norm_num at this
      exact mem_filter.2 ⟨mem_univ _, b.2.1, b.2.2, this⟩
    · obtain ⟨_, h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hb)
      refine ⟨⟨b, h1, h2⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), rfl⟩
      norm_num; exact h3
  · rintro ⟨b, hb1, hb2⟩ ht hl x hx y hy
    rcases b with d | Q | Q | b
    · exact (bx_diam (hd2 _) hx hy).trans (hd1 _)
    · refine (bx_diam (hd2 _) hx hy).trans ?_
      have := hd1 Q.1
      rwa [T.Cs_lev _ Q.2] at this
    · refine (bx_diam (side_pos A.odd.pos Q.1).le hx hy).trans ?_
      simp only [side, lv]; push_cast; rw [pow_succ]
      have : (0 : ℝ) < (A.L : ℝ) ^ Q.1.lev := by positivity
      nlinarith
    · exact absurd trivial ht
  · rintro ⟨b, hb1, hb2⟩ ht hl
    rcases b with c | Q | Q | b
    · obtain ⟨b, h1, h2, h3, z, h4, h5⟩ := cell_pred (T := T) hS hb1.1 (lt_of_lt_of_le hl hj)
      refine ⟨⟨b, h1, h2.trans hl⟩, h3, ct A.L c.1, ct_mem (hd2 _), z, h4, h5.trans ?_⟩
      have : (0 : ℝ) < (A.L : ℝ) ^ (c.1.lev + 1) := by positivity
      simp only [lv]; linarith
    · simp only [lv] at hl; omega
    · -- `Q` 上方的胞腔
      set c : A.C := ⟨Q.1, T.Qs_cell _ Q.2⟩ with hc
      have hcm : Q.1.lev ≤ c.1.lev ∧ A.Infl c.1 Q.1 := ⟨le_rfl, fun k => by
        have := side_pos A.odd.pos Q.1
        simp only [hc, sub_self, abs_zero, mul_zero]; positivity⟩
      have hcE : c ∈ Ef S σ := (hb1.2.2.1 c hcm.1 hcm.2).1
      obtain ⟨b, h1, h2, h3, z, h4, h5⟩ := cell_pred (T := T) hS hcE (lt_of_lt_of_le hl hj)
      refine ⟨⟨b, h1, h2.trans hl⟩, lt_of_lt_of_le h3 ?_, ct A.L Q.1, ct_mem (side_pos A.odd.pos Q.1).le, z, h4, h5.trans ?_⟩
      · have h6 := Finset.le_sup (f := fun c : A.C => (pre S σ c).card)
          (mem_filter.2 ⟨mem_univ c, hcm⟩ : c ∈ univ.filter fun d : A.C => Q.1.lev ≤ d.1.lev ∧ A.Infl d.1 Q.1)
        simp only [tim]; omega
      · have : (0 : ℝ) < (A.L : ℝ) ^ (Q.1.lev + 1) := by positivity
        simp only [lv, hc]; linarith
    · exact absurd trivial ht

end

end Alg

end Reveal

end ConformalPhi4
