import ConformalPhi4.Abstract.Mode

/-! 两个谱判据。探针在主方向上有定量下界时，传播不会损失标度指数。
当读数再多衰减一个空间尺度时，整个轨道都落在快方向。 -/
open Filter Topology
namespace ConformalPhi4.Point
noncomputable section
set_option maxHeartbeats 800000

variable {b d h θ : ℝ}

/-- 这里的 a 是一次列的带符号系数，r 是未投影余项的混合范数。 -/
structure OddOrbit (b d h θ : ℝ) (a r : ℕ → ℝ) : Prop where
  gap : Abstract.Gap b d h θ
  nn : ∀ i, 0 ≤ r i
  coeff : ∀ i, |a (i+1) - b * a i| ≤ b/8 * r i
  rest : ∀ i, r (i+1) ≤ h * |a i| + d * r i

namespace OddOrbit
variable {a r : ℕ → ℝ} (o : OddOrbit b d h θ a r)
include o

lemma rest_bound {K q : ℝ} (hK : 0 ≤ K) (hq : b/2 ≤ q)
    (ht : ∀ i, θ * |a i| ≤ r i + K*q^i) (n : ℕ) :
    r n ≤ (r 0 + 2*K) * q^n := by
  have hb := o.gap.pos
  have hp : 0 < q := by linarith
  induction n with
  | zero => rw [pow_zero,mul_one]; linarith
  | succ i ih =>
    have h₁ := mul_le_mul_of_nonneg_right o.gap.tiny (abs_nonneg (a i))
    have h₂ := mul_le_mul_of_nonneg_right o.gap.fast (o.nn i)
    have h₃ := mul_le_mul_of_nonneg_left (ht i) hb.le
    have h₄ := mul_le_mul_of_nonneg_left ih hb.le
    have h₅ := mul_le_mul_of_nonneg_right hq
      (mul_nonneg (add_nonneg (o.nn 0) (mul_nonneg zero_le_two hK)) (pow_nonneg hp.le i))
    rw [pow_succ]
    linarith only [o.rest i,h₁,h₂,h₃,h₄,h₅,
      mul_nonneg (mul_nonneg hb.le (o.nn 0)) (pow_nonneg hp.le i)]

theorem control {K q : ℝ} (hK : 0 ≤ K) (hq : b/2 ≤ q)
    (ht : ∀ i, θ * |a i| ≤ r i + K*q^i) (n : ℕ) :
    |a n| ≤ (r 0 + 3*K) / θ * q^n := by
  rw [div_mul_eq_mul_div,le_div_iff₀ o.gap.width]
  linarith only [ht n,o.rest_bound hK hq ht n]

private lemma cone {i : ℕ} (hi : r i ≤ |a i|) :
    r (i+1) ≤ |a (i+1)| ∧ (3*b/4)*|a i| ≤ |a (i+1)| := by
  have hb := o.gap.pos
  have hc := abs_sub_abs_le_abs_sub (b * a i) (a (i+1))
  rw [abs_mul,abs_of_pos hb,abs_sub_comm] at hc
  have h₁ := mul_le_mul_of_nonneg_right o.gap.fast (o.nn i)
  have h₂ := mul_le_mul_of_nonneg_left hi hb.le
  have hh : h ≤ b/4 := o.gap.tiny.trans
    (mul_le_of_le_one_left (by positivity) o.gap.small)
  have h₃ := mul_le_mul_of_nonneg_right hh (abs_nonneg (a i))
  constructor <;> linarith only [hc,o.coeff i,o.rest i,h₁,h₂,h₃,mul_nonneg hb.le (o.nn i)]

theorem fast {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ i, θ * |a i| ≤ r i + K*(b/2)^i) (n : ℕ) :
    r n ≤ (h+d)^n * r 0 ∧ |a n| ≤ (h+d)^n * r 0 := by
  have hb := o.gap.pos
  have safe (i) : |a i| ≤ r i := by
    by_contra! hi
    have hg (k : ℕ) : r (i+k) ≤ |a (i+k)| ∧
        (3*b/4)^k * |a i| ≤ |a (i+k)| := by
      induction k with
      | zero => simpa using hi.le
      | succ k ih =>
        obtain ⟨h₁,h₂⟩ := o.cone ih.1
        rw [← Nat.add_assoc,pow_succ',mul_assoc]
        exact ⟨h₁,(mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans h₂⟩
    let M := (r 0 + 3*K)/θ * (b/2)^i
    have hq : 0 < 3*b/4 := by positivity
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (b/2)/(3*b/4) by positivity)
      ((div_lt_one hq).mpr (by linarith))).const_mul M
    rw [mul_zero] at hlim
    refine (not_lt_of_ge (ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)))
      ((o.nn i).trans_lt hi)
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hq _),mul_comm |a i|]
    refine (hg k).2.trans ((o.control hK le_rfl ht (i+k)).trans_eq ?_)
    rw [pow_add,← mul_assoc]
  have hr (i : ℕ) : r i ≤ (h+d)^i * r 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      refine (o.rest i).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left ih (add_nonneg o.gap.hn o.gap.dn)))
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (safe i) o.gap.hn) le_rfl
  exact ⟨hr n,(safe n).trans (hr n)⟩

end OddOrbit
end
end ConformalPhi4.Point
