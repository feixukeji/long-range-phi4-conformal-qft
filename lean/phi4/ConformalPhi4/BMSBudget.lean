import ConformalPhi4.BMSUniformDrift

/-! 临界轨道中的小量预算。所有阈值只依赖选定的常数。 -/

open Filter Topology
namespace ConformalPhi4.BMS
noncomputable section

theorem eventually_power_le (A : ℝ) {B p q : ℝ} (hb : 0 < B) (hp : q < p) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, A * e ^ p ≤ B * e ^ q := by
  have h := sub_pos.mpr hp
  have ht : Tendsto (fun e : ℝ => A * e ^ (p-q)) (𝓝[>] 0) (𝓝 (A * 0 ^ (p-q))) :=
    ((Real.continuousAt_rpow_const 0 _ (Or.inr h.le)).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul A
  rw [Real.zero_rpow h.ne', mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const hb] with e he he'
  have he0 : 0 < e := he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg he0.le q))
  rw [mul_assoc, ← Real.rpow_add he0, sub_add_cancel]

abbrev ηB : ℝ := 1/64
abbrev rB : ℝ := 11/4 - ηB

def smallBoxCost (lo hi CL D : ℝ) (L : ℕ) (e : ℝ) : Prop :=
  2 * e ^ (3/2 : ℝ) ≤ (lo/2) * e ^ (1:ℝ) ∧
  CL * hi ^ (9/4 : ℝ) * e ^ (9/4 : ℝ) ≤ 1 * e ^ (2:ℝ) ∧
  CL * hi ^ (3/4 : ℝ) * e ^ (11/4 : ℝ) ≤ ((L:ℝ)^(-(1/4):ℝ)/2) * e ^ rB ∧
  CL * hi ^ (11/4 : ℝ) * e ^ (11/4 : ℝ) ≤ ((L:ℝ)^(-(1/4):ℝ)/2) * e ^ rB ∧
  4 * D * e ^ (3:ℝ) ≤ 1 * e ^ rB

theorem eventually_smallBoxCost {lo : ℝ} (hl : 0 < lo) (hi CL D : ℝ)
    (L : ℕ) (hL : 0 < L) :
    ∀ᶠ e in 𝓝[>] 0, smallBoxCost lo hi CL D L e := by
  have hc : 0 < (L:ℝ)^(-(1/4):ℝ)/2 := by positivity
  unfold smallBoxCost
  exact (eventually_power_le _ (by positivity) (by norm_num)).and
    ((eventually_power_le _ one_pos (by norm_num)).and
    ((eventually_power_le _ hc (by norm_num [rB, ηB])).and
    ((eventually_power_le _ hc (by norm_num [rB, ηB])).and
      (eventually_power_le _ one_pos (by norm_num [rB, ηB])))))

namespace RG
variable (s : RG)

structure Scales (lo hi D : ℝ) : Prop where
  lo_pos : 0 < lo
  lower : lo * s.ε ≤ s.gbar
  upper : s.gbar ≤ hi * s.ε
  small : s.ε ≤ 1/5
  large : 65536 ≤ (s.L : ℝ)
  qmax : s.q ≤ 2
  Kp : 0 < s.K₀
  Cp : 0 < s.Cₗ
  K1p : 0 < s.K₁
  Dn : 0 ≤ D
  kern : 2 * s.cw ≤ s.A
  amp : ∀ p : ℝ, p ∈ Set.Icc 0 3 → 2 ≤ s.A * lo ^ p
  lin : s.K₀ * (s.L : ℝ) ^ (-(2/5) : ℝ) ≤ s.contraction / 8
  cost : smallBoxCost lo hi s.Cₗ D s.L s.ε

variable {s} {lo hi D : ℝ}

namespace Scales
variable (H : s.Scales lo hi D)
include H

theorem hi_pos : 0 < hi := pos_of_mul_pos_left (s.gp.trans_le H.upper) s.pos.le

theorem lower_pow {p : ℝ} (hp : p ∈ Set.Icc 0 3) :
    2 * s.ε ^ p ≤ s.A * s.gbar ^ p := by
  have hA := (mul_pos (by norm_num) s.wp).le.trans H.kern
  calc
    _ ≤ (s.A * lo ^ p) * s.ε ^ p := mul_le_mul_of_nonneg_right (H.amp p hp)
      (Real.rpow_nonneg s.pos.le _)
    _ = s.A * (lo * s.ε) ^ p := by rw [mul_assoc, Real.mul_rpow H.lo_pos.le s.pos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg H.lo_pos.le s.pos.le) H.lower hp.1) hA

theorem upper_pow {p : ℝ} (hp : 0 ≤ p) : s.gbar ^ p ≤ hi^p * s.ε^p := by
  rw [← Real.mul_rpow H.hi_pos.le s.pos.le]
  exact Real.rpow_le_rpow s.gp.le H.upper hp

theorem q_sq : s.q ^ 2 ≤ 4 := by
  have hq : 0 ≤ s.q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (pow_le_pow_left₀ hq H.qmax 2).trans_eq (by norm_num)

theorem box : s.Box := by
  refine ⟨?_, H.lower_pow (by constructor <;> norm_num), H.kern, ?_,
    H.lower_pow (by constructor <;> norm_num)⟩
  · have h := H.cost.1
    rw [Real.rpow_one, div_mul_eq_mul_div] at h
    exact h.trans (div_le_div_of_nonneg_right H.lower (by norm_num))
  · have h := mul_le_mul_of_nonneg_left (H.lower_pow (p := 3/4-1/64) (by constructor <;> norm_num))
      (sq_nonneg s.ε)
    refine le_trans (le_of_eq ?_) h
    rw [mul_left_comm (s.ε^2), ← Real.rpow_two, ← Real.rpow_add s.pos]
    unfold r
    congr 2
    norm_num

theorem rem : s.RemBudget := by
  obtain ⟨_, h₁, h₂, h₃, _⟩ := H.cost
  have hc (p : ℝ) (hp : 0 ≤ p) :
      s.Cₗ * s.gbar ^ p ≤ s.Cₗ * hi ^ p * s.ε ^ p := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.upper_pow hp) H.Cp.le
  refine ⟨H.box, ?_, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le s.L1 (by linarith [H.small])) H.Kp.le) H.lin
  · rw [one_mul, Real.rpow_two] at h₁
    exact (hc _ (by norm_num)).trans h₁
  · refine (mul_le_mul_of_nonneg_left (hc _ (by norm_num)) (sq_nonneg _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_two, ← Real.rpow_add s.pos,
      show (2:ℝ)+3/4 = 11/4 by norm_num]
    rw [div_mul_eq_mul_div] at h₂
    exact h₂
  · rw [div_mul_eq_mul_div] at h₃
    exact (hc _ (by norm_num)).trans h₃

end Scales
end RG
end
end ConformalPhi4.BMS
