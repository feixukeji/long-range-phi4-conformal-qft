/-
定理 F 的准备：水平族的几何，带插入的条件配分函数，坏块数的下界。
-/
import ConformalPhi4.EnS
import ConformalPhi4.Tower
import ConformalPhi4.NearE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-! ### 水平族的几何 -/

section geo

variable {L : ℕ} {Om : ℕ → Finset Pos}

lemma ex_round {q : ℤ} (hq : 0 < q) (b : ℤ) : ∃ a : ℤ, 2 * |b - q * a| ≤ q := by
  refine ⟨(2 * b + q) / (2 * q), ?_⟩
  have h1 := Int.mul_ediv_self_le (x := 2 * b + q) (k := 2 * q) (by omega)
  have h2 := Int.lt_mul_ediv_self_add (x := 2 * b + q) (k := 2 * q) (by omega)
  set w := (2 * b + q) / (2 * q)
  have h3 : |b - q * w| ≤ q / 2 ∨ 2 * |b - q * w| ≤ q := by
    right
    rcases abs_cases (b - q * w) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  rcases h3 with h | h
  · have := Int.mul_ediv_self_le (x := q) (k := 2) (by norm_num); linarith
  · exact h

/-- 深处的块下面的块都在 `Ω_1` 中。 -/
lemma lev_deep (h : Levels L Om) : ∀ (k : ℕ) (a : Pos), a ∈ Om (k + 1) → ∀ b : Pos, (∀ i, 2 * |b i - (L : ℤ) ^ k * a i| ≤ (L : ℤ) ^ k) → b ∈ Om 1
  | 0, a, ha, b, hb => by
    have : b = a := funext fun i => by
      have := hb i; rw [pow_zero, one_mul] at this
      have h2 := abs_nonneg (b i - a i)
      have h3 : |b i - a i| = 0 := by omega
      linarith [abs_eq_zero.1 h3]
    rw [this]; exact ha
  | k + 1, a, ha, b, hb => by
    have hL : (180 : ℤ) ≤ L := by exact_mod_cast h.large
    have hq : 0 < (L : ℤ) ^ k := by positivity
    choose a' ha' using fun i => ex_round hq (b i)
    refine lev_deep h k a' (h.nest (k + 1) a ha a' fun i => ?_) b ha'
    have h1 := ha' i; have h2 := hb i
    rw [pow_succ] at h2
    have h3 : (L : ℤ) ^ k * |a' i - L * a i| ≤ (L : ℤ) ^ k * (10 * L) := by
      calc (L : ℤ) ^ k * |a' i - L * a i| = |(L : ℤ) ^ k * (a' i - L * a i)| := by rw [abs_mul, abs_of_pos hq]
        _ = |(b i - (L : ℤ) ^ k * L * a i) - (b i - (L : ℤ) ^ k * a' i)| := by congr 1; ring
        _ ≤ |b i - (L : ℤ) ^ k * L * a i| + |b i - (L : ℤ) ^ k * a' i| := abs_sub _ _
        _ ≤ _ := by nlinarith
    exact le_of_mul_le_mul_left h3 hq

/-- 同上，允许较大的距离。 -/
lemma lev_deep' (h : Levels L Om) {k : ℕ} {a : Pos} (ha : a ∈ Om (k + 2)) {b : Pos} (hb : ∀ i, |b i - (L : ℤ) ^ (k + 1) * a i| ≤ 9 * (L : ℤ) ^ (k + 1)) : b ∈ Om 1 := by
  have hL : (180 : ℤ) ≤ L := by exact_mod_cast h.large
  have hq : 0 < (L : ℤ) ^ k := by positivity
  choose a' ha' using fun i => ex_round hq (b i)
  refine lev_deep h k a' (h.nest (k + 1) a ha a' fun i => ?_) b ha'
  have h1 := ha' i; have h2 := hb i
  rw [pow_succ] at h2
  have h3 : (L : ℤ) ^ k * |a' i - L * a i| ≤ (L : ℤ) ^ k * (10 * L) := by
    calc (L : ℤ) ^ k * |a' i - L * a i| = |(L : ℤ) ^ k * (a' i - L * a i)| := by rw [abs_mul, abs_of_pos hq]
      _ = |(b i - (L : ℤ) ^ k * L * a i) - (b i - (L : ℤ) ^ k * a' i)| := by congr 1; ring
      _ ≤ |b i - (L : ℤ) ^ k * L * a i| + |b i - (L : ℤ) ^ k * a' i| := abs_sub _ _
      _ ≤ _ := by nlinarith
  exact le_of_mul_le_mul_left h3 hq

/-- 若 `p` 上面的 `L^K`-块在 `Ω_K` 中，则 `p` 附近的单位块都在 `Ω_1` 的内部。 -/
lemma lev_S (h : Levels L Om) {K : ℕ} (hK : 2 ≤ K) {p : Pos} (hp : (up (L := L))^[K] ⟨0, p⟩ ∈ act Om K) {x : Pos} (hx : ∀ i, |x i - p i| ≤ (L : ℤ) ^ K) : (⟨0, x⟩ : Blk) ∈ mg L Om 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hL : (180 : ℤ) ≤ L := by exact_mod_cast h.large
  obtain ⟨h1, h2⟩ := iter_up h ⟨0, p⟩ (k + 2)
  obtain ⟨h3, h4⟩ := mem_act.1 hp
  set Q := (up (L := L))^[k + 2] ⟨0, p⟩ with hQ
  have hlev : Q.lev = k + 2 := h3
  have hq : 0 < (L : ℤ) ^ (k + 1) := by positivity
  have h5 : par L x ∈ Om 1 := by
    refine lev_deep' h (k := k) (a := Q.pos) (hlev ▸ h4) fun i => ?_
    have a1 := h2 i
    have a2 := hx i
    have a3 := par_bound h.odd (x i)
    have e1 : ctr L (⟨0, p⟩ : Blk) i = p i := by simp [ctr]
    have e2 : ctr L Q i = (L : ℤ) ^ (k + 1) * L * Q.pos i := by rw [ctr, hlev]; ring
    have e3 : side L Q = (L : ℤ) ^ (k + 1) * L := by rw [side, hlev]; ring
    have e4 : side L (⟨0, p⟩ : Blk) = 1 := by simp [side]
    rw [e1, e2, e3, e4] at a1
    have e5 : (L : ℤ) ^ (k + 2) = (L : ℤ) ^ (k + 1) * L := by ring
    rw [e5] at a2
    have a4 : par L x i = (x i + (L : ℤ) / 2) / L := rfl
    rw [← a4] at a3
    have a5 : (L : ℤ) * |par L x i - (L : ℤ) ^ (k + 1) * Q.pos i| ≤ L * (9 * (L : ℤ) ^ (k + 1)) := by
      have b1 : (0 : ℤ) < L := by omega
      calc (L : ℤ) * |par L x i - (L : ℤ) ^ (k + 1) * Q.pos i| = |L * (par L x i - (L : ℤ) ^ (k + 1) * Q.pos i)| := by rw [abs_mul, abs_of_pos b1]
        _ = |(x i - p i) + (p i - (L : ℤ) ^ (k + 1) * L * Q.pos i) - (x i - L * par L x i)| := by congr 1; ring
        _ ≤ |(x i - p i) + (p i - (L : ℤ) ^ (k + 1) * L * Q.pos i)| + |x i - L * par L x i| := abs_sub _ _
        _ ≤ (|x i - p i| + |p i - (L : ℤ) ^ (k + 1) * L * Q.pos i|) + |x i - L * par L x i| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by nlinarith
    exact le_of_mul_le_mul_left a5 (by omega)
  refine mem_mg.2 ⟨rfl, ?_, h5⟩
  refine h.nest 0 _ h5 x fun i => ?_
  have a3 := par_bound h.odd (x i)
  have a4 : par L x i = (x i + (L : ℤ) / 2) / L := rfl
  rw [← a4] at a3
  have := abs_nonneg (x i - L * par L x i)
  linarith

/-- 上面的块在更高的水平中，则本身也在。 -/
lemma act_down (h : Levels L Om) (x : Blk) {j : ℕ} (hj : (up (L := L))^[j + 1] x ∈ act Om (x.lev + (j + 1))) : (up (L := L))^[j] x ∈ act Om (x.lev + j) := by
  obtain ⟨h1, h2⟩ := mem_act.1 hj
  obtain ⟨h3, -⟩ := iter_up h x j
  refine mem_act.2 ⟨h3, ?_⟩
  rw [Function.iterate_succ_apply'] at h2
  exact h.child h2

lemma act_anti (h : Levels L Om) (p : Pos) {K j : ℕ} (hKj : K ≤ j) (hj : (up (L := L))^[j] ⟨0, p⟩ ∈ act Om j) : (up (L := L))^[K] ⟨0, p⟩ ∈ act Om K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKj
  induction d with
  | zero => exact hj
  | succ d ih =>
    refine ih (by omega) ?_
    have h1 := act_down (j := K + d) h ⟨0, p⟩ (by simpa [add_assoc] using hj)
    simpa using h1

end geo

end FC

end Flow

end ConformalPhi4
