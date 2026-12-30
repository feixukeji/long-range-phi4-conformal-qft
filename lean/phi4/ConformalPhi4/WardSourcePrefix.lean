import ConformalPhi4.WardJoinedRates

/-! A fixed initial segment may be estimated by the same bound on the
total and even parts. The scalar starts at zero at the handoff. -/
namespace ConformalPhi4.Abstract
noncomputable section
variable {K s r t : ℝ} {c b e : ℕ → ℝ} {l j : ℕ}

def prepend (l : ℕ) (z : ℝ) (a : ℕ → ℝ) (i : ℕ) := if i < l then z else a (i-l)

lemma prepend_at (l : ℕ) (a : ℕ → ℝ) (z : ℝ) (i : ℕ) :
    prepend l z a (l+i) = a i := by simp [prepend]

lemma prepend_before (a : ℕ → ℝ) (z : ℝ) (hi : j < l) :
    prepend l z a j = z := if_pos hi

lemma prepend_succ {a : ℕ → ℝ} (hi : j < l) (h₀ : a 0 ≤ t) :
    prepend l t a (j+1) ≤ t := by
  unfold prepend
  split
  · exact le_rfl
  · rw [show j+1-l = 0 by omega]; exact h₀

theorem MarkRecursion.prefixAt (h : MarkRecursion K s r (j+l) c b e) (p : Budget K s r)
    (hK : 1 ≤ K*s^(j+l)) (hc : c 0 = 0) (ht : b 0 ≤ t) :
    MarkRecursion K s r j (prepend l 0 c) (prepend l t b) (prepend l t e) := by
  have h₀ := (h.even 0).trans ((h.size 0).trans ht)
  have hs := p.pos
  have hr := p.rp
  have hk := p.kn
  have hsmall {i} (hi : i < l) : t ≤ K*s^(j+i)*t :=
    le_mul_of_one_le_left h₀ (hK.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs.le p.sl.le (Nat.add_le_add_left hi.le j)) hk))
  constructor
  · intro i
    unfold prepend; split; exact h₀; exact h.even _
  · intro i
    unfold prepend; split; exact le_rfl; exact h.size _
  · intro i
    by_cases hi : i < l
    · have he : prepend l 0 c (i+1) = 0 := by
        unfold prepend
        split; rfl
        rw [show i+1-l = 0 by omega,hc]
      rw [he,prepend_before _ _ hi,prepend_before _ _ hi,sub_zero,abs_zero]
      positivity
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [Nat.add_assoc,prepend_at,prepend_at,prepend_at]
    exact h.scalar a
  · intro i
    by_cases hi : i < l
    · rw [prepend_before b _ hi,prepend_before c _ hi,abs_zero,zero_add]
      exact (prepend_succ hi ht).trans ((hsmall hi).trans (le_add_of_nonneg_left (by positivity)))
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    simp only [Nat.add_assoc,prepend_at]
    simpa only [Nat.add_assoc] using h.total a
  · intro i
    by_cases hi : i < l
    · rw [prepend_before e _ hi,prepend_before b _ hi,prepend_before c _ hi,
        abs_zero,mul_zero,add_zero,← mul_assoc K]
      exact (prepend_succ hi ((h.size 0).trans ht)).trans
        ((hsmall hi).trans (le_add_of_nonneg_left (by positivity)))
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    simp only [Nat.add_assoc,prepend_at]
    simpa only [Nat.add_assoc] using h.same a

theorem MarkRecursion.prefix (h : MarkRecursion K s r l c b e) (p : Budget K s r)
    (hK : 1 ≤ K*s^l) (hc : c 0 = 0) (ht : b 0 ≤ t) :
    MarkRecursion K s r 0 (prepend l 0 c) (prepend l t b) (prepend l t e) :=
  MarkRecursion.prefixAt (l := l) (by rw [zero_add]; exact h) p (by rw [zero_add]; exact hK) hc ht

end
end ConformalPhi4.Abstract
