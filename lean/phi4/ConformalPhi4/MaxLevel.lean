/-
§15.3：由“坏块”决定的最大水平族。

`bad j a`：第 `j ≥ 1` 层的块 `a` 碰到 `A_j`。`Om j` 由下往上确定：`Ω_0` 是给定的有限箱子 `Bx`；`L^{j+1}`-块
`a ∈ Ω_{j+1}`，当且仅当它不坏、`j + 1 ≤ J`，并且周围 `10 L` 个 `L^j`-块以内都在 `Ω_j` 中。

* `levels`：它是水平族（(15.4)）。
* `anti`：`bad` 越多，`Ω` 越小。
* `near_bad`：**(15.5)**：不在 `Ω_j` 中的块与某个层 `j' ≤ j` 的坏块的距离 `≤ 11 L^j`。
-/
import ConformalPhi4.Tiling

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

open Tiling ConformalPhi4.Lattice

open Classical in
section

/-- 位置。 -/
abbrev Pos := Fin 3 → ℤ

variable (L J : ℕ) (Bx : Finset Pos) (bad : ℕ → Pos → Prop)

/-- 最大的水平族。 -/
noncomputable def Om : ℕ → Finset Pos
  | 0 => Bx
  | j + 1 => ((Om j).image (par L)).filter fun a => j + 1 ≤ J ∧ ¬ bad (j + 1) a ∧
      ∀ b : Pos, (∀ i, |b i - L * a i| ≤ 10 * L) → b ∈ Om j

variable {L J Bx bad}

lemma mem_Om_succ (hL : 0 < L) {j : ℕ} {a : Pos} : a ∈ Om L J Bx bad (j + 1) ↔ j + 1 ≤ J ∧ ¬ bad (j + 1) a ∧
    ∀ b : Pos, (∀ i, |b i - L * a i| ≤ 10 * L) → b ∈ Om L J Bx bad j := by
  rw [Om, mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, _, h⟩
  refine mem_image.2 ⟨fun i => L * a i, h _ fun i => ?_, par_mul hL a⟩
  rw [sub_self, abs_zero]; positivity

lemma levels (hodd : Odd L) (hL : 180 ≤ L) : Levels L (Om L J Bx bad) :=
  ⟨hodd, hL, fun _ _ ha => ((mem_Om_succ hodd.pos).1 ha).2.2⟩

lemma Om_le {j : ℕ} (hL : 0 < L) (hj : 1 ≤ j) {a : Pos} (ha : a ∈ Om L J Bx bad j) : j ≤ J := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ((mem_Om_succ hL).1 ha).1

lemma Om_top (hL : 0 < L) : Om L J Bx bad (J + 1) = ∅ :=
  eq_empty_of_forall_notMem fun _ ha => absurd ((mem_Om_succ hL).1 ha).1 (by omega)

lemma not_bad {j : ℕ} (hL : 0 < L) (hj : 1 ≤ j) {a : Pos} (ha : a ∈ Om L J Bx bad j) : ¬ bad j a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ((mem_Om_succ hL).1 ha).2.1

lemma anti (hL : 0 < L) {bad' : ℕ → Pos → Prop} (h : ∀ j a, bad j a → bad' j a) :
    ∀ j, Om L J Bx bad' j ⊆ Om L J Bx bad j
  | 0 => Subset.refl _
  | j + 1 => fun a ha => by
    obtain ⟨h1, h2, h3⟩ := (mem_Om_succ hL).1 ha
    exact (mem_Om_succ hL).2 ⟨h1, fun hb => h2 (h _ _ hb), fun b hb => anti hL h j (h3 b hb)⟩

/-- **(15.5)**。距离以中心计，逐个坐标。 -/
theorem near_bad (hL : 180 ≤ L) : ∀ (j : ℕ), j ≤ J → ∀ a : Pos, a ∉ Om L J Bx bad j →
    ∃ j' ≤ j, ∃ a' : Pos, (if j' = 0 then a' ∉ Bx else bad j' a') ∧
      ∀ i, |ctr L ⟨j, a⟩ i - ctr L ⟨j', a'⟩ i| ≤ 11 * (L : ℤ) ^ j
  | 0, _, a, ha => ⟨0, le_rfl, a, by simpa [Om] using ha, fun i => by simp⟩
  | j + 1, hj, a, ha => by
    have hLp : 0 < L := by omega
    by_cases hb : bad (j + 1) a
    · exact ⟨j + 1, le_rfl, a, by simpa using hb, fun i => by rw [sub_self, abs_zero]; positivity⟩
    · rw [mem_Om_succ hLp] at ha
      push Not at ha
      obtain ⟨b, hb1, hb2⟩ := ha hj hb
      obtain ⟨j', h1, a', h2, h3⟩ := near_bad hL j (by omega) b hb2
      refine ⟨j', by omega, a', h2, fun i => ?_⟩
      have h4 := h3 i
      have h5 := hb1 i
      have hp : (0 : ℤ) < (L : ℤ) ^ j := by positivity
      have hLz : (180 : ℤ) ≤ L := by exact_mod_cast hL
      have h6 : |ctr L ⟨j + 1, a⟩ i - ctr L ⟨j, b⟩ i| ≤ 10 * (L : ℤ) ^ (j + 1) := by
        have : ctr L ⟨j + 1, a⟩ i - ctr L ⟨j, b⟩ i = (L : ℤ) ^ j * -(b i - L * a i) := by
          simp only [ctr]; ring
        rw [this, abs_mul, abs_neg, abs_of_pos hp, pow_succ]
        nlinarith
      have h7 := abs_sub_le (ctr L ⟨j + 1, a⟩ i) (ctr L ⟨j, b⟩ i) (ctr L ⟨j', a'⟩ i)
      have h8 : 11 * (L : ℤ) ^ j ≤ (L : ℤ) ^ (j + 1) := by rw [pow_succ]; nlinarith
      linarith

/-- 层 `j` 的块在 `Ω_j` 中，则它的祖先链以下都在：第 `j' ≤ j` 层、中心相距 `≤ 5 L^j` 的块都在 `Ω_{j'}` 中。 -/
theorem deep (hodd : Odd L) (hL : 180 ≤ L) {j : ℕ} : ∀ (d : ℕ) {a : Pos}, a ∈ Om L J Bx bad (j + d + 1) → ∀ b : Pos,
    (∀ i, |ctr L ⟨j, b⟩ i - ctr L ⟨j + d + 1, a⟩ i| ≤ 9 * (L : ℤ) ^ (j + d + 1)) → b ∈ Om L J Bx bad j
  | 0, a, ha, b, hb => by
    refine ((mem_Om_succ hodd.pos).1 ha).2.2 b fun i => ?_
    have h1 := hb i
    have hp : (0 : ℤ) < (L : ℤ) ^ j := by positivity
    have : ctr L ⟨j, b⟩ i - ctr L ⟨j + 0 + 1, a⟩ i = (L : ℤ) ^ j * (b i - L * a i) := by
      simp only [ctr, add_zero]; ring
    rw [this, abs_mul, abs_of_pos hp, add_zero, pow_succ] at h1
    by_contra hc; push Not at hc
    nlinarith
  | d + 1, a, ha, b, hb => by
    -- `b` 的第 `j + d + 1` 层祖先
    have hlv := levels (J := J) (Bx := Bx) (bad := bad) hodd hL
    obtain ⟨h1, h2⟩ := iter_up hlv ⟨j, b⟩ (d + 1)
    set y := (up (L := L))^[d + 1] ⟨j, b⟩ with hy
    have hy1 : y.lev = j + d + 1 := by rw [h1]; ring
    have hLz : (180 : ℤ) ≤ L := by exact_mod_cast hL
    have hq : (0 : ℤ) < (L : ℤ) ^ (j + d + 1) := by positivity
    have hs : ∀ i, 2 * |ctr L ⟨j, b⟩ i - ctr L y i| ≤ (L : ℤ) ^ (j + d + 1) := fun i => by
      have h3 := h2 i
      have h4 := side_pos hodd.pos (⟨j, b⟩ : Blk)
      have h5 : side L y = (L : ℤ) ^ (j + d + 1) := by rw [side, hy1]
      linarith
    have h3 : y.pos ∈ Om L J Bx bad (j + d + 1) := by
      refine ((mem_Om_succ hodd.pos).1 ha).2.2 y.pos fun i => ?_
      have h4 := hs i
      have h5 := hb i
      have h6 := abs_sub_le (ctr L y i) (ctr L ⟨j, b⟩ i) (ctr L ⟨j + (d + 1) + 1, a⟩ i)
      rw [abs_sub_comm (ctr L y i) (ctr L ⟨j, b⟩ i)] at h6
      have e1 : ctr L y i - ctr L ⟨j + (d + 1) + 1, a⟩ i = (L : ℤ) ^ (j + d + 1) * (y.pos i - L * a i) := by
        simp only [ctr, hy1]; ring
      have e2 : (L : ℤ) ^ (j + (d + 1) + 1) = (L : ℤ) ^ (j + d + 1) * L := by ring
      rw [e1, abs_mul, abs_of_pos hq] at h6
      rw [e2] at h5
      by_contra hc; push Not at hc
      nlinarith
    refine deep hodd hL d h3 b fun i => ?_
    have h4 := hs i
    have h5 : ctr L ⟨j + d + 1, y.pos⟩ i = ctr L y i := by simp only [ctr, hy1]
    rw [h5]; linarith [abs_nonneg (ctr L ⟨j, b⟩ i - ctr L y i)]

end

end Reveal

end ConformalPhi4
