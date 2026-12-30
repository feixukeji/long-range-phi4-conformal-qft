/-
引理 15.12，近处：终块铺满 `𝖰` 且互不相交；权 `ϖ`。
-/
import ConformalPhi4.ShF5

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

section

variable {L : ℕ}

lemma cof_uniq (hL : 0 < L) {Q : Blk} {x : E3} (h : x ∈ Qh L Q) : Q = cof L Q.lev x := by
  refine Blk.ext rfl (funext fun k => ?_)
  have h1 := h k (mem_univ _)
  have hq : (0 : ℝ) < (L : ℝ) ^ Q.lev := by have : (0 : ℝ) < L := by exact_mod_cast hL
                                            positivity
  show Q.pos k = ⌊x k / (L : ℝ) ^ Q.lev + 1 / 2⌋
  symm
  rw [Int.floor_eq_iff]
  have h2 : (Q.pos k : ℝ) - 1 / 2 ≤ x k / (L : ℝ) ^ Q.lev := by rw [le_div_iff₀ hq, mul_comm]; exact h1.1
  have h3 : x k / (L : ℝ) ^ Q.lev < (Q.pos k : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hq, mul_comm]; exact h1.2
  constructor <;> linarith

lemma cof_par (hL : Odd L) (j : ℕ) (x : E3) : par L (cof L j x).pos = (cof L (j + 1) x).pos := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have h1 := cof_mem hL.pos j x
  refine congrArg Blk.pos (cof_uniq (L := L) (Q := ⟨j + 1, par L (cof L j x).pos⟩) (x := x) hL.pos fun k _ => ?_)
  have h2 := h1 k (mem_univ _)
  have hq : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  set a := (cof L j x).pos k with ha
  have h3 := par_bound hL a
  set p : ℤ := (a + (L : ℤ) / 2) / L with hp
  have h4 : |a - L * p| * 2 ≤ (L : ℤ) - 1 := by linarith
  have h5 := abs_le.1 (show |2 * (a - L * p)| ≤ (L : ℤ) - 1 by rw [abs_mul]; simpa [mul_comm] using h4)
  have h6 : (2 * ((a : ℝ) - L * p)) ≤ L - 1 := by exact_mod_cast h5.2
  have h7 : -((L : ℝ) - 1) ≤ 2 * ((a : ℝ) - L * p) := by exact_mod_cast h5.1
  show x k ∈ Ico ((L : ℝ) ^ (j + 1) * ((p : ℝ) - 1 / 2)) ((L : ℝ) ^ (j + 1) * ((p : ℝ) + 1 / 2))
  have h8 : (L : ℝ) ^ j * ((a : ℝ) - 1 / 2) ≤ x k := h2.1
  have h9 : x k < (L : ℝ) ^ j * ((a : ℝ) + 1 / 2) := h2.2
  rw [pow_succ]
  constructor
  · refine le_trans ?_ h8
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · refine lt_of_lt_of_le h9 ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hq.le

end

open Classical in
section

variable {s : SD} {b : Sm} {S : Strat (s.alg b).C} {σ : (s.alg b).C → Yc}

/-- 终块盖住 `𝖰` 的邻域。 -/
theorem fin_cover {x : E3} (hx : ∀ k, |x k| ≤ s.M) : ∃ Q ∈ fin' S σ, x ∈ Qh s.L Q := by
  set p : ℕ → Prop := fun j => (cof s.L j x).pos ∈ Ωf S σ j with hp
  have h0 : p 0 := by
    show (cof s.L 0 x).pos ∈ s.Bx
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    have h1 := abs_le.1 (hx k)
    show -(s.M : ℤ) ≤ ⌊x k / (s.L : ℝ) ^ 0 + 1 / 2⌋ ∧ ⌊x k / (s.L : ℝ) ^ 0 + 1 / 2⌋ ≤ (s.M : ℤ)
    rw [pow_zero, div_one]
    refine ⟨Int.le_floor.2 (by push_cast; linarith), Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; linarith))⟩
  set j := Nat.findGreatest p s.J with hj
  have h1 : p j := Nat.findGreatest_spec (P := p) (Nat.zero_le _) h0
  have h2 : j ≤ s.J := Nat.findGreatest_le _
  refine ⟨cof s.L j x, mem_fin'.2 ⟨h2, h1, ?_⟩, cof_mem s.odd.pos j x⟩
  show par s.L (cof s.L j x).pos ∉ Ωf S σ (j + 1)
  rw [cof_par s.odd]
  intro h3
  by_cases h4 : j + 1 ≤ s.J
  · have := Nat.le_findGreatest (P := p) h4 h3; omega
  · have h5 : j + 1 ≤ s.J := Om_le s.odd.pos (by omega) h3
    omega

/-- 终块互不相交。 -/
theorem fin_disj {Q Q' : Blk} (hQ : Q ∈ fin' S σ) (hQ' : Q' ∈ fin' S σ) {x : E3} (h : x ∈ Qh s.L Q) (h' : x ∈ Qh s.L Q') : Q = Q' := by
  have hL := s.odd.pos
  have key : ∀ {Q Q' : Blk}, Q ∈ fin' S σ → Q' ∈ fin' S σ → x ∈ Qh s.L Q → x ∈ Qh s.L Q' → ¬ Q.lev < Q'.lev := fun {Q Q'} hQ hQ' h h' hlt => by
    have e := cof_uniq hL h; have e' := cof_uniq hL h'
    have hlev := lev_Ω (A := s.alg b) (Ef S σ) σ
    have h1 : ∀ n j, j + n = Q'.lev → (cof s.L j x).pos ∈ Ωf S σ j := fun n => by
      induction n with
      | zero => intro j hj; have : j = Q'.lev := by omega
                rw [this, ← e']; exact (mem_fin'.1 hQ').2.1
      | succ n ih =>
        intro j hj
        refine hlev.nest j _ (ih (j + 1) (by omega)) _ fun k => ?_
        rw [← cof_par s.odd]
        have h2 := par_bound s.odd ((cof s.L j x).pos k)
        have h3 : 2 * |(cof s.L j x).pos k - s.L * par s.L (cof s.L j x).pos k| ≤ s.L - 1 := h2
        have := abs_nonneg ((cof s.L j x).pos k - s.L * par s.L (cof s.L j x).pos k)
        show |(cof s.L j x).pos k - s.L * par s.L (cof s.L j x).pos k| ≤ 10 * s.L
        linarith
    refine (mem_fin'.1 hQ).2.2 ?_
    rw [e]
    show par s.L (cof s.L Q.lev x).pos ∈ Ωf S σ (Q.lev + 1)
    rw [cof_par s.odd]
    exact h1 (Q'.lev - (Q.lev + 1)) (Q.lev + 1) (by omega)
  have h1 := key hQ hQ' h h'; have h2 := key hQ' hQ h' h
  have h3 : Q.lev = Q'.lev := by omega
  rw [cof_uniq hL h, cof_uniq hL h', h3]

end

end FC

end Flow

end ConformalPhi4
