/-
模型的协方差：胞腔与 `τ > T` 覆盖 `|x| < R_g` 处的场所需的全部噪声；`X₁` 的平移为零。
-/
import ConformalPhi4.Mdl

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal Tiling ConformalPhi4.Lattice

namespace CD

lemma Tl_disj {L : ℕ} (hL : 1 < L) {i j : ℕ} (hij : i ≠ j) : Disjoint (Tl L i) (Tl L j) := by
  wlog h : i < j generalizing i j
  · exact (this (Ne.symm hij) (by omega)).symm
  rw [Set.disjoint_left]
  intro τ h1 h2
  have h3 := Tl_le (by omega : 0 < L) h1
  unfold Tl at h2
  rw [if_neg (by omega)] at h2
  have h4 : (L : ℝ) ^ (i + 1) ≤ (L : ℝ) ^ j := pow_le_pow_right₀ (by exact_mod_cast hL.le) (by omega)
  linarith [h2.1]

lemma cel_disj {L : ℕ} (hL : 1 < L) {c c' : Blk} (h : c ≠ c') : Disjoint (cel L c) (cel L c') := by
  by_cases hl : c.lev = c'.lev
  · exact Set.disjoint_prod.2 (Or.inr (Qh_disj hl (by omega) h))
  · exact Set.disjoint_prod.2 (Or.inl (Tl_disj hL hl))

/-- 每个 `τ ∈ (0, L^{J+1}]` 属于唯一一层。 -/
lemma ex_lev {L : ℕ} (hL : 1 < L) {J : ℕ} {τ : ℝ} (h0 : 0 < τ) (h : τ ≤ (L : ℝ) ^ (J + 1)) : ∃ i ≤ J, τ ∈ Tl L i := by
  induction J with
  | zero => exact ⟨0, le_rfl, by unfold Tl; rw [if_pos rfl]; exact ⟨h0, by simpa using h⟩⟩
  | succ J ih =>
    by_cases h1 : τ ≤ (L : ℝ) ^ (J + 1)
    · obtain ⟨i, hi, h2⟩ := ih h1; exact ⟨i, by omega, h2⟩
    · exact ⟨J + 1, le_rfl, by unfold Tl; rw [if_neg (by omega)]; exact ⟨not_le.1 h1, h⟩⟩

end CD

namespace Md

open Classical in
section

variable (m : Md)

lemma L1' : 1 < m.s.L := by have := m.s.large; omega

/-- 全部噪声所在的集合。 -/
def U : Set (ℝ × E3) := (⋃ c : m.C, CD.cel m.s.L c.1) ∪ {p : ℝ × E3 | m.K.T < p.1}

lemma cel_T (c : m.C) : Disjoint (CD.cel m.s.L c.1) {p : ℝ × E3 | m.K.T < p.1} := by
  rw [Set.disjoint_left]
  rintro p h1 (h2 : m.K.T < p.1)
  have h3 := CD.Tl_le m.Lp h1.1
  have h4 : c.1.lev ≤ m.s.J := (m.s.mem_Cl.1 c.2).1
  have h5 : (m.s.L : ℝ) ^ (c.1.lev + 1) ≤ (m.s.L : ℝ) ^ (m.s.J + 1) := pow_le_pow_right₀ m.s.L1.le (by omega)
  rw [m.hT] at h2; linarith

/-- 积分的分解。 -/
theorem int_split {f : ℝ × E3 → ℝ} (hf : Integrable f volume) : (∑ c : m.C, ∫ p in CD.cel m.s.L c.1, f p) + ∫ p in {p : ℝ × E3 | m.K.T < p.1}, f p = ∫ p in m.U, f p := by
  have hd : Pairwise (Function.onFun Disjoint fun c : m.C => CD.cel m.s.L c.1) := fun c c' h => CD.cel_disj m.L1' fun h1 => h (Subtype.ext h1)
  rw [U, setIntegral_union (Set.disjoint_iUnion_left.2 fun c => m.cel_T c) (CD.gtT_meas _) hf.integrableOn hf.integrableOn,
    integral_iUnion (s := fun c : m.C => CD.cel m.s.L c.1) (fun c => CD.cel_meas c.1) hd hf.integrableOn, tsum_fintype]

/-- 覆盖。 -/
theorem U_cov (l : List (Fin 3)) {x : E3} (hx : ‖x‖ < m.Rg) {p : ℝ × E3} (hp : p ∉ m.U) : m.s.D.kS l x p = 0 := by
  by_contra h
  apply hp
  have h0 : 0 < p.1 := by by_contra h0; exact h (if_neg h0)
  by_cases hT : m.K.T < p.1
  · exact Or.inr hT
  · left
    rw [m.hT, not_lt] at hT
    obtain ⟨i, hi, h1⟩ := CD.ex_lev m.L1' h0 hT
    have h2 : ‖x - p.2‖ ≤ p.1 / 4 + 1 / 16 := by
      by_contra h2
      exact h (by rw [CD.kS, if_pos h0]; exact m.s.D.S_supp h0 (not_le.1 h2) l)
    have h3 := CD.cof_mem m.Lp i p.2
    refine Set.mem_iUnion.2 ⟨⟨CD.cof m.s.L i p.2, m.s.mem_Cl.2 ⟨hi, fun k => ?_⟩⟩, ⟨h1, h3⟩⟩
    have h4 := CD.Qh_dist h3 k
    have h5 := m.s.pos_le (x := p.2 k) (j := i) (m := (CD.cof m.s.L i p.2).pos k) (e := 1 / 2) (by
      have e : ((ctr m.s.L (CD.cof m.s.L i p.2) k : ℤ) : ℝ) = (m.s.L : ℝ) ^ i * ((CD.cof m.s.L i p.2).pos k : ℤ) := by simp only [ctr]; push_cast; rfl
      rw [← e]; exact h4.trans (le_of_eq (by show (m.s.L : ℝ) ^ i / 2 = _; ring)))
    have h6 := norm_le_pi_norm (x - p.2) k
    have h7 := norm_le_pi_norm x k
    rw [Pi.sub_apply, Real.norm_eq_abs] at h6
    rw [Real.norm_eq_abs] at h7
    have h8 : |p.2 k| ≤ |x k| + |x k - p.2 k| := by have := abs_sub_abs_le_abs_sub (p.2 k) (x k); rw [abs_sub_comm] at this; linarith
    have h9 := m.cov
    have h10 : |(((CD.cof m.s.L i p.2).pos k : ℤ) : ℝ)| ≤ (m.s.Mc : ℝ) := by
      have : 0 < (m.s.L : ℝ) ^ (m.s.J + 1) := by have := m.s.L0; positivity
      linarith
    exact_mod_cast h10

/-- 平移后的场在 `x` 处的改变。 -/
theorem shift_val (v : CD.HW) {x : E3} (hx : ‖x‖ < m.Rg) :
    (((m.s.D.GB m.K).K.tst (m.rT v) + ∑ c, (m.s.D.GG m.s.L c.1).K.tst (m.rc c v) : Sm) : E3 → ℝ) x = ⟪v, m.s.D.kv [] x⟫ := by
  have hi : Integrable (fun p => (v : ℝ × E3 → ℝ) p * (m.s.D.kv [] x : ℝ × E3 → ℝ) p) volume := (Lp.memLp v).integrable_mul (Lp.memLp _)
  have e1 : ((m.s.D.GB m.K).K.tst (m.rT v) : E3 → ℝ) x = ∫ p in {p : ℝ × E3 | m.K.T < p.1}, (v : ℝ × E3 → ℝ) p * (m.s.D.kv [] x : ℝ × E3 → ℝ) p := by
    rw [Kr.tst_apply]
    have h4 := m.s.D.GB_kv m.K [] (U := Metric.ball 0 m.Rg) Metric.isOpen_ball (fun y hy => m.hχ y (mem_ball_zero_iff.1 hy)) (mem_ball_zero_iff.2 hx)
    rw [show (m.s.D.GB m.K).K.k x = _ from h4, rT, CD.vA_inner2, CD.vA_inner]
  have e2 : ∀ c : m.C, ((m.s.D.GG m.s.L c.1).K.tst (m.rc c v) : E3 → ℝ) x = ∫ p in CD.cel m.s.L c.1, (v : ℝ × E3 → ℝ) p * (m.s.D.kv [] x : ℝ × E3 → ℝ) p := fun c => by
    rw [Kr.tst_apply, show (m.s.D.GG m.s.L c.1).K.k x = _ from m.s.D.ker_kv m.Lp c.1 [] x, rc, CD.vA_inner2, CD.vA_inner]
  show ((m.s.D.GB m.K).K.tst (m.rT v) : E3 → ℝ) x + ((∑ c, (m.s.D.GG m.s.L c.1).K.tst (m.rc c v) : Sm) : E3 → ℝ) x = _
  rw [Submodule.coe_sum, Finset.sum_apply, e1, Finset.sum_congr rfl fun c _ => e2 c, add_comm, m.int_split hi]
  have hUm : MeasurableSet m.U := (MeasurableSet.iUnion fun c : m.C => CD.cel_meas c.1).union (CD.gtT_meas _)
  rw [← integral_indicator hUm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(m.s.D.kS_mem [] x).coeFn_toLp] with p hp
  have hp' : (m.s.D.kv [] x : ℝ × E3 → ℝ) p = m.s.D.kS [] x p := hp
  by_cases h : p ∈ m.U
  · rw [indicator_of_mem h, real_inner_eq_re_inner ℝ]; simp [mul_comm]
  · rw [indicator_of_notMem h, hp', m.U_cov [] hx h]; simp

/-- 方差不超过范数。 -/
theorem N_le (v : CD.HW) : m.N v ≤ ‖v‖ ^ 2 := by
  have hi : Integrable (fun p => (v : ℝ × E3 → ℝ) p * (v : ℝ × E3 → ℝ) p) volume := (Lp.memLp v).integrable_mul (Lp.memLp _)
  have hn : ‖v‖ ^ 2 = ∫ p, (v : ℝ × E3 → ℝ) p * (v : ℝ × E3 → ℝ) p := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ⟪(v : ℝ × E3 → ℝ) p, (v : ℝ × E3 → ℝ) p⟫ = _
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  have e2 : ∀ (A : Set (ℝ × E3)) (hA : MeasurableSet A), ‖CD.vA A hA v‖ ^ 2 = ∫ p in A, (v : ℝ × E3 → ℝ) p * (v : ℝ × E3 → ℝ) p := fun A hA => by
    rw [← real_inner_self_eq_norm_sq, CD.vA_inner2, CD.vA_inner]
  unfold N rc rT
  simp only [e2]
  rw [m.int_split hi, hn]
  exact setIntegral_le_integral hi (ae_of_all _ fun p => mul_self_nonneg _)

end

end Md

end FC

end Flow

end ConformalPhi4
