/-
命题 15.10：取期望以后的能量不等式。
-/
import ConformalPhi4.EnC

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} (b : Sm) {K : SD.Cut s} (H : EH v K) {z : Pos} {ρ₀ ρ : ℕ} (R : Rgn K z ρ)

/-- 内部。 -/
structure Inn (K : SD.Cut s) (z : Pos) (ρ₀ ρ : ℕ) : Prop where
  le : ρ₀ ≤ ρ
  a0 : ∀ x : E3, (∀ k, |x k - z k| ≤ ρ₀ + 3 * (s.L : ℝ) ^ (s.J + 1)) → (K.a : E3 → ℝ) x = 0

/-- 环。 -/
def Rng (s : SD) (z : Pos) (ρ₀ ρ : ℕ) (Q : Blk) : Prop := InR s.L z ρ Q ∧ ¬ InR s.L z ρ₀ Q

variable (I : Inn K z ρ₀ ρ)

lemma pw1 (s : SD) {i : ℕ} (h : i ≤ s.J + 1) : (s.L : ℝ) ^ i ≤ (s.L : ℝ) ^ (s.J + 1) := pow_le_pow_right₀ s.L1.le h

lemma pwp (s : SD) : (0 : ℝ) < (s.L : ℝ) ^ (s.J + 1) := by have := s.L0; positivity

lemma InR_real {Q : Blk} {r : ℕ} (h : InR s.L z r Q) (k : Fin 3) : |(ctr s.L Q k : ℝ) - z k| ≤ r := by exact_mod_cast h k

lemma InR_of {Q : Blk} {r : ℕ} (h : ∀ k, |(ctr s.L Q k : ℝ) - z k| ≤ r) : InR s.L z r Q := fun k => by exact_mod_cast h k

include R in
lemma InR_nm {Q : Blk} (h : ‖(ct s.L Q : E3) - K.z‖ ≤ K.r₂ + 6 * (s.L : ℝ) ^ (s.J + 1)) : InR s.L z ρ Q := InR_of fun k => by
  have h1 := (norm_le_pi_norm ((ct s.L Q : E3) - K.z) k).trans (h.trans R.hρ)
  rw [Pi.sub_apply, Real.norm_eq_abs, R.hz k] at h1
  exact h1

include I in
lemma In1 {c : Blk} (h : InR s.L z ρ₀ c) : (K.a : E3 → ℝ) (ct s.L c) = 0 := I.a0 _ fun k => by
  have h1 := InR_real h k
  have := pwp s
  show |(ctr s.L c k : ℝ) - z k| ≤ _
  linarith

include I in
lemma In2 {c : Blk} (hc : c.lev ≤ s.J) (h : InR s.L z ρ₀ c) : ¬ (SD.cpt K b).Rg c := by
  rintro ⟨y, hy, hne⟩
  refine hne ?_
  have h1 : (K.a : E3 → ℝ) y = 0 := I.a0 _ fun k => by
    have h1 := InR_real h k
    have h2 := (norm_le_pi_norm (y - (ct s.L c : E3)) k).trans (Bc_ct (A := s.alg b) hy)
    rw [Pi.sub_apply, Real.norm_eq_abs] at h2
    have h2' : |y k - (ctr s.L c k : ℝ)| ≤ (s.L : ℝ) ^ (c.lev + 1) := h2
    have h3 := pw1 s (show c.lev + 1 ≤ s.J + 1 by omega)
    have h4 := abs_sub_le (y k) (ctr s.L c k : ℝ) (z k)
    have := pwp s
    linarith
  show (K.a : E3 → ℝ) y = (K.a : E3 → ℝ) (ct s.L c)
  rw [h1, In1 I h]

include I in
lemma In3 {Q : Blk} (hc : Q.lev ≤ s.J) (h : InR s.L z ρ₀ Q) : ∀ x ∈ Qh s.L Q, (K.a : E3 → ℝ) x = 0 := fun x hx => I.a0 _ fun k => by
  have h1 := InR_real h k
  have h2 := Qh_dist hx k
  have h3 := pw1 s (show Q.lev ≤ s.J + 1 by omega)
  have h4 := abs_sub_le (x k) (ctr s.L Q k : ℝ) (z k)
  have := pwp s
  have : (0 : ℝ) < (s.L : ℝ) ^ Q.lev := by have := s.L0; positivity
  linarith

/-- 截断函数在 `Bc` 上不是常数时靠近中心。 -/
lemma Rg_near {c : Blk} (hc : c.lev ≤ s.J) (h : (SD.cpt K b).Rg c) : ‖(ct s.L c : E3) - K.z‖ ≤ K.r₂ + (s.L : ℝ) ^ (s.J + 1) := by
  obtain ⟨y, hy, hne⟩ := h
  have h1 := Bc_ct (A := s.alg b) hy
  have h1' : ‖y - (ct s.L c : E3)‖ ≤ (s.L : ℝ) ^ (s.J + 1) := h1.trans (pw1 s (show c.lev + 1 ≤ s.J + 1 by omega))
  by_contra h2; push Not at h2
  have := pwp s
  refine hne ?_
  have h3 : K.r₂ < ‖y - K.z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (ct s.L c : E3) y K.z
    rw [norm_sub_rev (ct s.L c : E3) y] at this
    linarith
  show (K.a : E3 → ℝ) y = (K.a : E3 → ℝ) (ct s.L c)
  rw [K.a_out y h3, K.a_out (ct s.L c) (by linarith)]

include R in
/-- 补偿只在区域中。 -/
lemma gv_near {E : Finset (s.alg b).C} {σ : (s.alg b).C → Yc} {d : (s.alg b).C} (h : (SD.cpt K b).gv E σ d ≠ 0) : InR s.L z ρ d.1 := by
  have hd := (s.mem_Cl.1 d.2).1
  have hp := pwp s
  have hdQ : ∀ {x : E3}, x ∈ Qh s.L d.1 → ‖(ct s.L d.1 : E3) - x‖ ≤ (s.L : ℝ) ^ (s.J + 1) := fun {x} hx => by
    refine (pi_norm_le_iff_of_nonneg hp.le).2 fun k => ?_
    have h1 := Qh_dist hx k
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    have h2 := pw1 s (show d.1.lev ≤ s.J + 1 by omega)
    have : (0 : ℝ) < (s.L : ℝ) ^ d.1.lev := by have := s.L0; positivity
    show |x k - (ctr s.L d.1 k : ℝ)| ≤ _
    linarith
  refine InR_nm R ?_
  by_contra h1; push Not at h1
  refine h ?_
  have k1 : ∀ c ∈ E, (SD.cpt K b).g1 d c (σ c) = 0 := fun c _ => by
    have h2 := (SD.ok K b).g1_le d c (σ c)
    rw [if_neg] at h2
    · exact norm_le_zero_iff.1 h2
    · rintro ⟨h3, _, _, x, hx1, hx2⟩
      have hc := (s.mem_Cl.1 c.2).1
      have h4 := Rg_near b hc h3
      have h5 := hdQ hx1
      have h6 : ‖x - (ct s.L c.1 : E3)‖ ≤ (s.L : ℝ) ^ (s.J + 1) := by
        refine (pi_norm_le_iff_of_nonneg hp.le).2 fun k => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have a1 := (hx2 k).trans ((SD.ok K b).Sq_r c.1)
        have b4 : ((s.r : ℝ) + 1 / 2) * (s.L : ℝ) ^ c.1.lev ≤ (s.L : ℝ) ^ (s.J + 1) := by
          have c1 : (2 * s.r + 4 : ℝ) ≤ s.L := by exact_mod_cast (s.alg b).r_le
          have c2 := pw1 s (show c.1.lev + 1 ≤ s.J + 1 by omega)
          have c3 : (0 : ℝ) < (s.L : ℝ) ^ c.1.lev := by have := s.L0; positivity
          rw [pow_succ] at c2
          nlinarith
        exact a1.trans b4
      have h7 := norm_sub_le_norm_sub_add_norm_sub (ct s.L d.1 : E3) x K.z
      have h8 := norm_sub_le_norm_sub_add_norm_sub x (ct s.L c.1 : E3) K.z
      linarith
  have k2 : ∀ P ∈ s.Cs, (SD.cpt K b).g2 d P = 0 := fun P hP => by
    have h2 := (SD.ok K b).g2_le d hP
    rw [if_neg] at h2
    · exact norm_le_zero_iff.1 h2
    · rintro ⟨h3, _, x, hx1, hx2⟩
      obtain ⟨y, hy⟩ : ∃ y, ((SD.cpt K b).FQ P : E3 → ℝ) y ≠ 0 := by
        by_contra h4; push Not at h4; exact h3 (Subtype.ext (funext h4))
      obtain ⟨h4, h5⟩ := (SD.cpt K b).FQ_near hy
      have h6 := hdQ hx1
      have h7 : ‖x - y‖ ≤ 3 * (s.L : ℝ) ^ (s.J + 1) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have a1 : |x k - (ctr s.L P k : ℝ)| ≤ (s.L : ℝ) ^ s.J + (s.L : ℝ) ^ (s.J + 1) := hx2 k
        have a2 : |y k - (ctr s.L P k : ℝ)| ≤ (s.L : ℝ) ^ s.J := h4 k
        have a3 := pw1 s (Nat.le_succ s.J)
        have a4 := abs_sub_le (x k) (ctr s.L P k : ℝ) (y k)
        rw [abs_sub_comm (ctr s.L P k : ℝ) (y k)] at a4
        linarith
      have h8 := norm_sub_le_norm_sub_add_norm_sub (ct s.L d.1 : E3) x K.z
      have h9 := norm_sub_le_norm_sub_add_norm_sub x y K.z
      have h5' : ‖y - K.z‖ ≤ K.r₂ := h5
      linarith
  show -(∑ c ∈ E, _ + ∑ Q ∈ s.Cs, _) = 0
  rw [Finset.sum_eq_zero k1, Finset.sum_eq_zero k2, add_zero, neg_zero]

variable {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W)

include R I hW in
/-- 一个胞腔的代价。 -/
lemma cost_le (σ : (s.alg b).C → Yc) {c : (s.alg b).C} (hc : c ∈ Ef (St b K) σ) :
    (St b K).cost W (pre (St b K) σ c) σ c ≤ ENNReal.ofReal ((if ¬ InR s.L z ρ₀ c.1 then Reveal.hc W (pre (St b K) σ c) σ c else 0) +
      (if Rng s z ρ₀ ρ c.1 then Reveal.hc W (pre (St b K) σ c) σ c else 0) + ‖(SD.cpt K b).gv (pre (St b K) σ c) σ c‖ ^ 2) := by
  have h0 : 0 ≤ Reveal.hc W (pre (St b K) σ c) σ c := hc_nonneg hW (pre_spec (S := St b K) rfl hc).1 σ
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ‖(St b K).g (pre (St b K) σ c) σ c‖ = ‖(SD.cpt K b).gv (pre (St b K) σ c) σ c‖ := lsv_norm _
  have e2 : (St b K).a c = (K.a : E3 → ℝ) (ct s.L c.1) := rfl
  rw [e1, e2, costf]
  set h := Reveal.hc W (pre (St b K) σ c) σ c
  set t := ‖(SD.cpt K b).gv (pre (St b K) σ c) σ c‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  have p1 : 0 ≤ if Rng s z ρ₀ ρ c.1 then h else 0 := by split_ifs <;> [exact h0; exact le_rfl]
  have p2 : 0 ≤ if ¬ InR s.L z ρ₀ c.1 then h else 0 := by split_ifs <;> [exact le_rfl; exact h0]
  by_cases h1 : (K.a : E3 → ℝ) (ct s.L c.1) = 1 ∧ t = 0
  · rw [if_pos h1]
    have h3 : ¬ InR s.L z ρ₀ c.1 := fun h3 => by rw [In1 I h3] at h1; exact zero_ne_one h1.1
    rw [if_pos h3]
    nlinarith [sq_nonneg t]
  rw [if_neg h1]
  by_cases h2 : (K.a : E3 → ℝ) (ct s.L c.1) = 0
  · rw [if_pos h2]; nlinarith [sq_nonneg t]
  rw [if_neg h2]
  have h3 : ¬ InR s.L z ρ₀ c.1 := fun h3 => h2 (In1 I h3)
  have h4 : InR s.L z ρ c.1 := by
    by_cases h5 : (K.a : E3 → ℝ) (ct s.L c.1) = 1
    · refine gv_near b R (E := pre (St b K) σ c) (σ := σ) (d := c) fun h6 => h1 ⟨h5, ?_⟩
      rw [ht, h6, norm_zero]
    · refine InR_nm R ?_
      by_contra h6; push Not at h6
      have := pwp s
      exact h5 (K.a_out _ (by linarith))
  rw [if_pos h3, if_pos ⟨h4, h3⟩]
  linarith

end

end FC

end Flow

end ConformalPhi4
