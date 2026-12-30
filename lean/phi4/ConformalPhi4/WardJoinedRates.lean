import ConformalPhi4.Abstract.Response

/-! Recover the joined estimate from the two actual parity recurrences,
retaining the absolute time of the incoming source. -/
open Filter Topology
namespace ConformalPhi4.Abstract
noncomputable section
variable {K s r z : ℝ} {c b e : ℕ → ℝ} {i n : ℕ}

structure MarkRecursion (K s r : ℝ) (i : ℕ) (c b e : ℕ → ℝ) : Prop where
  even : ∀ k, 0 ≤ e k
  size : ∀ k, e k ≤ b k
  scalar : ∀ k, |c (k+1) - c k| ≤ K * e k
  total : ∀ k, b (k+1) ≤ r * b k + K * s^(i+k) * (|c k| + b k)
  same : ∀ k, e (k+1) ≤ r*s * e k + K * (s^(i+k) * b k + (s^(i+k))^2 * |c k|)

namespace MarkRecursion
variable (h : MarkRecursion K s r i c b e) (p : Budget K s r)
include h p

theorem source : Source K s r c b e := by
  have hp := p.kn
  have hs := p.pos
  have hb (k) := (h.even k).trans (h.size k)
  have ha (k) : s^(i+k) ≤ s^k := pow_le_pow_of_le_one hs.le p.sl.le (Nat.le_add_left _ _)
  refine ⟨⟨hb,?_,?_⟩,h.even,h.size,?_,?_⟩
  · intro k
    rw [one_mul]
    exact (h.scalar k).trans (mul_le_mul_of_nonneg_left ((h.size k).trans
      (le_add_of_nonneg_right (by positivity))) hp)
  · intro k
    exact (h.total k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha k) hp) (add_nonneg (abs_nonneg _) (hb k))))
  · intro k
    exact (h.scalar k).trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hs.le _) (hb k))).trans (le_add_of_nonneg_right (by positivity))) hp)
  · intro k
    exact (h.same k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (ha k) (hb k))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (ha k) _) (abs_nonneg _))) hp))

theorem joined (h₀ : c 0 = 0) (hz : |z-c n| ≤ e n) :
    Joined K s r i n (e 0) (b 0) z := by
  have hp := p.kn
  have hs := p.pos
  have hb (k) := (h.even k).trans (h.size k)
  refine ⟨c,b,e,h.source p,h₀,?_,?_,le_rfl,le_rfl,hz⟩
  · intro k
    exact (h.scalar k).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hs.le _) (add_nonneg (hb k) (abs_nonneg _)))) hp)
  · intro k
    refine (h.same k).trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right p.rp.le p.sl.le) (h.even k)) ?_)
    rw [mul_assoc K,mul_add (s^(i+k))]
    have hs' := pow_le_one₀ hs.le p.sl.le (n := i+k)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hs') (abs_nonneg _))) hp

end MarkRecursion
end
end ConformalPhi4.Abstract
