/-
第 15.3 节的前因链计数：引理 15.4 的核心不等式 (15.9)，以及对尺度 `j` 的求和。
纯度量空间里的组合论证，不涉及场论，不用 [2]。
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Chains

/-- (15.9) 的权。`i` 是原因的层；`term a` 表示原因是 `D` 或 `ℝ³ ∖ 𝖰`，权恒为 1。
`j ≤ i + 1` 时权为 1，否则为 `L^{-(j-i-1)}`。 -/
noncomputable def weight (L : ℝ) (i j : ℕ) : ℝ := (L ^ (j - (i + 1)))⁻¹

lemma weight_nonneg {L : ℝ} (hL : 1 ≤ L) (i j : ℕ) : 0 ≤ weight L i j := by
  unfold weight; positivity

/-- **(15.9)**。`A` 是全部原因的有限集，`time` 是出现的次序，`i a` 是层，`N a` 是集合。
假设：层 `< j` 的非终端原因有更早的前因，距离 `≤ 3n L^{i+1}`，且直径 `≤ 5 L^{i+1}`。
点 `q` 与某个原因 `a₀` 的距离 `≤ 3n L^j`。则与 `q` 的距离 `≤ 12 n L^j` 的原因的权之和 `≥ 1`。 -/
theorem one_le_sum_weight {X A : Type*} [PseudoMetricSpace X] [Fintype A] {L n : ℝ} (hL : 1 ≤ L)
    (hn : 5 ≤ n) (N : A → Set X) (i time : A → ℕ) (term : A → Prop) [DecidablePred term] {j : ℕ}
    (hdiam : ∀ a, ¬ term a → i a < j → ∀ x ∈ N a, ∀ y ∈ N a, dist x y ≤ 5 * L ^ (i a + 1))
    (hpred : ∀ a, ¬ term a → i a < j → ∃ b, time b < time a ∧
      ∃ y ∈ N a, ∃ x ∈ N b, dist y x ≤ 3 * n * L ^ (i a + 1))
    (q : X) (near : Finset A) (hnear : ∀ a, a ∈ near ↔ ∃ x ∈ N a, dist q x ≤ 12 * n * L ^ j)
    {a₀ : A} (h₀ : ∃ x ∈ N a₀, dist q x ≤ 3 * n * L ^ j) :
    1 ≤ ∑ a ∈ near, if term a then 1 else weight L (i a) j := by
  classical
  set W : A → ℝ := fun a => if term a then 1 else weight L (i a) j with hW
  have hW0 : ∀ a, 0 ≤ W a := fun a => by
    simp only [hW]; split_ifs
    · exact zero_le_one
    · exact weight_nonneg hL _ _
  have hLj : 0 < L ^ j := by positivity
  let Sg : ℕ → ℝ := fun T => ∑ a ∈ near.filter fun a => time a ≤ T, W a
  have hSmono : ∀ T, Sg T ≤ ∑ a ∈ near, W a := fun T =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hW0 a
  -- 归纳断言
  have key : ∀ T a, time a = T → ∀ x ∈ N a, dist q x ≤ 12 * n * L ^ j →
      1 ≤ Sg T ∨ 12 * n * L ^ j < dist q x + 4 * n * L ^ j * Sg T := by
    intro T
    induction T using Nat.strong_induction_on with
    | _ T ih =>
      intro a haT x hx hqx
      have hamem : a ∈ near := (hnear a).2 ⟨x, hx, hqx⟩
      have hWa : W a ≤ Sg T :=
        single_le_sum (f := W) (fun b _ => hW0 b) (mem_filter.2 ⟨hamem, haT.le⟩)
      by_cases hstop : term a ∨ j ≤ i a
      · left
        refine le_trans (le_of_eq ?_) hWa
        simp only [hW]
        split_ifs with ht
        · rfl
        · have hji : j ≤ i a := hstop.resolve_left ht
          simp [weight, Nat.sub_eq_zero_of_le (hji.trans (Nat.le_succ _))]
      · push Not at hstop
        obtain ⟨hta, hij⟩ := hstop
        obtain ⟨b, hb, y, hy, x', hx', hyx⟩ := hpred a hta hij
        have hWeq : L ^ (i a + 1) = L ^ j * W a := by
          simp only [hW, if_neg hta, weight]
          have : L ^ j = L ^ (i a + 1) * L ^ (j - (i a + 1)) := by
            rw [← pow_add]; congr 1; omega
          rw [this, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        have hLi : 0 < L ^ (i a + 1) := by positivity
        have hd : dist q x' ≤ dist q x + 4 * n * L ^ j * W a := by
          have h1 := dist_triangle4 q x y x'
          have h2 := hdiam a hta hij x hx y hy
          have h3 : 5 * L ^ (i a + 1) + 3 * n * L ^ (i a + 1) ≤ 4 * n * L ^ (i a + 1) := by
            nlinarith
          have h4 : 4 * n * L ^ (i a + 1) = 4 * n * L ^ j * W a := by rw [hWeq]; ring
          linarith
        have hc : 0 ≤ 4 * n * L ^ j := by positivity
        by_cases hfar : dist q x' ≤ 12 * n * L ^ j
        · have hsum : W a + Sg (time b) ≤ Sg T := by
            have hnot : a ∉ near.filter fun a => time a ≤ time b := by
              simp only [mem_filter, not_and, not_le]
              intro _; omega
            have : W a + Sg (time b) =
                ∑ c ∈ insert a (near.filter fun a => time a ≤ time b), W c := by
              rw [sum_insert hnot]
            rw [this]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => hW0 c
            intro c hc
            rcases mem_insert.1 hc with rfl | hc
            · exact mem_filter.2 ⟨hamem, haT.le⟩
            · obtain ⟨h5, h6⟩ := mem_filter.1 hc
              exact mem_filter.2 ⟨h5, by omega⟩
          rcases ih (time b) (haT ▸ hb) b rfl x' hx' hfar with h | h
          · left; linarith [hW0 a]
          · right
            have := mul_le_mul_of_nonneg_left hsum hc
            linarith
        · right
          have := mul_le_mul_of_nonneg_left hWa hc
          linarith [not_le.1 hfar]
  obtain ⟨x, hx, hqx⟩ := h₀
  have hnL : 0 < n * L ^ j := by positivity
  rcases key _ a₀ rfl x hx (by nlinarith) with h | h
  · exact h.trans (hSmono _)
  · refine le_trans ?_ (hSmono (time a₀))
    by_contra hlt
    push Not at hlt
    have : 4 * n * L ^ j * Sg (time a₀) ≤ 4 * n * L ^ j * 1 :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    linarith

/-- 对 `j` 求和：起点 `m ≤ i + 1`、集合直径 `≤ 5 L^{i+1}` 的原因，与它的距离 `≤ 12 n L^j` 的
`L^j`-块至多 `C (1 + 5 L^{i+1-j})³` 个（`j ≤ i+1`）、`216 C` 个（`j > i+1`），所以它名下的总权
`≤ 463 C L^{3(i+1-m)}`。 -/
theorem sum_over_scales {L : ℝ} (hL : 2 ≤ L) (p M : ℕ) :
    ∑ k ∈ range (p + 1), (1 + 5 * L ^ k) ^ 3 + 216 * ∑ k ∈ range M, (L ^ (k + 1))⁻¹
      ≤ 463 * L ^ (3 * p) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h1 : ∑ k ∈ range (p + 1), (1 + 5 * L ^ k) ^ 3 ≤ 216 * ∑ k ∈ range (p + 1), (L ^ 3) ^ k := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hk : 1 ≤ L ^ k := one_le_pow₀ hL1
    calc (1 + 5 * L ^ k) ^ 3 ≤ (6 * L ^ k) ^ 3 := by gcongr; linarith
      _ = 216 * (L ^ 3) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 3 k]; norm_num
  have h2 : ∑ k ∈ range (p + 1), (L ^ 3) ^ k ≤ 8 / 7 * (L ^ 3) ^ p := by
    have hL3 : 8 ≤ L ^ 3 := by nlinarith [sq_nonneg (L - 2), sq_nonneg L]
    clear h1
    induction p with
    | zero => norm_num
    | succ p ih =>
      rw [sum_range_succ]
      have : (L ^ 3) ^ (p + 1) = L ^ 3 * (L ^ 3) ^ p := by ring
      have h0 : 0 < (L ^ 3) ^ p := by positivity
      nlinarith
  have h3 : ∑ k ∈ range M, (L ^ (k + 1))⁻¹ ≤ 1 := by
    have h4 : ∀ M : ℕ, ∑ k ∈ range M, (L ^ (k + 1))⁻¹ ≤ 1 - ((2 : ℝ) ^ M)⁻¹ := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ]
        have h5 : (L ^ (M + 1))⁻¹ ≤ ((2 : ℝ) ^ (M + 1))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hL _)
        have h6 : ((2 : ℝ) ^ M)⁻¹ = 2 * ((2 : ℝ) ^ (M + 1))⁻¹ := by
          rw [pow_succ, mul_inv]; ring
        linarith
    exact (h4 M).trans (by linarith [show (0:ℝ) < ((2 : ℝ) ^ M)⁻¹ by positivity])
  have h7 : (1 : ℝ) ≤ L ^ (3 * p) := one_le_pow₀ hL1
  have h8 : (L ^ 3) ^ p = L ^ (3 * p) := (pow_mul L 3 p).symm
  rw [h8] at h2
  nlinarith

end Chains

end ConformalPhi4
