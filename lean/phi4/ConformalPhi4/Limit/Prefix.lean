import ConformalPhi4.Limit.Convergence

/-! 把单块递推接回第零步。有限前段用常数包络，预算一次扩大。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Abstract (Source Budget)

def prefixAt (d : ℕ) (G : ℝ) (u : ℕ → ℝ) (m : ℕ) :=
  if m < d then G else u (m-d)

variable {c b e : ℕ → ℝ} {K J s r G : ℝ} {d : ℕ}

lemma prefixAt_add (G : ℝ) (u : ℕ → ℝ) (d i : ℕ) : prefixAt d G u (d+i) = u i := by
  simp [prefixAt]

lemma prefix_source (p : Budget K s r) (h : Source K s r c b e)
    (hc : c 0 = 0) (hb : b 0 ≤ G) (hj : K ≤ J * (s^d)^2) (hJ : 0 ≤ J) :
    Source J s r (fun i => c (i-d)) (prefixAt d G b) (prefixAt d G e) ∧
      |c (0-d)| + prefixAt d G b 0 ≤ G := by
  have hp := p.pos
  have hg := (h.nonneg 0).trans hb
  have hs : s^d ≤ 1 := pow_le_one₀ hp.le p.sl.le
  have hn : 0 ≤ s^d := by positivity
  have hk : K ≤ J*s^d :=
    hj.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hn hs (by decide)) hJ)
  have hk' := hk.trans (mul_le_of_le_one_right hJ hs)
  have ha (i) (hi : i < d) : 1 ≤ J * s^i := p.K1.trans (hk.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le p.sl.le hi.le) hJ))
  have hx (i) (hi : i < d) : prefixAt d G b (i+1) ≤ G := by
    unfold prefixAt
    split
    · exact le_rfl
    rwa [Nat.sub_eq_zero_of_le hi]
  have hy (i) (hi : i < d) : prefixAt d G e (i+1) ≤ G := by
    unfold prefixAt
    split
    · exact le_rfl
    rw [Nat.sub_eq_zero_of_le hi]; exact (h.even_le 0).trans hb
  have hr := p.rp
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · intro i
    unfold prefixAt; split
    · exact hg
    exact h.nonneg _
  · intro i
    by_cases hi : i < d
    · rw [Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le hi.le,prefixAt,if_pos hi,sub_self,abs_zero]
      positivity
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [Nat.add_assoc d i 1,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,prefixAt_add,pow_add]
    have := h.nonneg i
    refine (h.increment i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk' this,
      mul_le_mul_of_nonneg_right hk (show 0 ≤ s^i * |c i| by positivity)]
  · intro i
    by_cases hi : i < d
    · rw [Nat.sub_eq_zero_of_le hi.le,hc,abs_zero,zero_add,show prefixAt d G b i = G by rw [prefixAt,if_pos hi]]
      exact (hx i hi).trans ((le_mul_of_one_le_left hg (ha i hi)).trans
        (le_add_of_nonneg_left (by positivity)))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [Nat.add_assoc d i 1,Nat.add_sub_cancel_left,prefixAt_add,prefixAt_add,pow_add,← mul_assoc J]
    have := h.nonneg i
    exact (h.contract i).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)))
  · intro i
    unfold prefixAt; split
    · exact hg
    exact h.even_nonneg _
  · intro i
    unfold prefixAt; split
    · exact le_rfl
    exact h.even_le _
  · intro i
    by_cases hi : i < d
    · rw [Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le hi.le,prefixAt,prefixAt,if_pos hi,
        if_pos hi,sub_self,abs_zero]
      positivity
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [Nat.add_assoc d i 1,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      prefixAt_add,prefixAt_add,pow_add,mul_pow]
    have := h.nonneg i
    refine (h.parity i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk' (h.even_nonneg i),
      mul_le_mul_of_nonneg_right hk (show 0 ≤ s^i * b i by positivity),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ (s^i)^2 * |c i| by positivity)]
  · intro i
    by_cases hi : i < d
    · rw [Nat.sub_eq_zero_of_le hi.le,hc,abs_zero,show prefixAt d G b i = G by rw [prefixAt,if_pos hi],
        show prefixAt d G e i = G by rw [prefixAt,if_pos hi],mul_zero,add_zero,← mul_assoc J]
      exact (hy i hi).trans ((le_mul_of_one_le_left hg (ha i hi)).trans
        (le_add_of_nonneg_left (by positivity)))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [Nat.add_assoc d i 1,Nat.add_sub_cancel_left,prefixAt_add,prefixAt_add,prefixAt_add,
      pow_add,mul_pow]
    have := h.nonneg i
    refine (h.project i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ s^i * b i by positivity),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ (s^i)^2 * |c i| by positivity)]
  rw [Nat.zero_sub,hc,abs_zero,zero_add,prefixAt]
  split
  · exact le_rfl
  simpa using hb

end
end ConformalPhi4.Limit
