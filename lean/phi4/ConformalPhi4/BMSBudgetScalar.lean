import ConformalPhi4.BMSBudget

/-! 选择 BK 的常数。K 不依赖 L，C 可以依赖 L，二者都不依赖 ε。 -/
namespace ConformalPhi4.BMS
noncomputable section

def errCoeff (hi K₀ K₁ : ℝ) := (1 + 6 * K₁) * (K₀ * hi ^ rB)
def orbitK (hi K₀ K₁ : ℝ) := errCoeff hi K₀ K₁ + 1
def orbitC (hi K₀ K₁ D : ℝ) :=
  max (errCoeff hi K₀ K₁ + 4 * D * (2*hi)^2) (4 * errCoeff hi K₀ K₁ + 32 * D * hi)

namespace RG.Scales
variable {s : RG} {lo hi D : ℝ} (H : s.Scales lo hi D)
include H

theorem ep : 0 < errCoeff hi s.K₀ s.K₁ := by
  have h := H.hi_pos
  have h₀ := H.Kp
  have h₁ := H.K1p
  unfold errCoeff
  positivity

theorem err_bound : s.err ≤ errCoeff hi s.K₀ s.K₁ * s.r := by
  have h₀ := H.Kp
  have h₁ := H.K1p
  have hg := s.gp
  have hL := Real.rpow_le_one_of_one_le_of_nonpos s.L1 (by norm_num : (-5:ℝ) ≤ 0)
  unfold errCoeff
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_of_le_one_right h₀.le hL) (H.upper_pow (by norm_num : 0 ≤ (11/4 - 1/64 : ℝ)))
    (Real.rpow_nonneg hg.le _) h₀.le) (by positivity)

theorem err_lower_exp (p : ℝ) (hp : p ≤ rB) : s.err ≤ errCoeff hi s.K₀ s.K₁ * s.ε ^ p :=
  H.err_bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge s.pos (H.small.trans (by norm_num)) hp) H.ep.le)

theorem xsmall : s.err + s.q ^ 2 * D * s.a ^ 2 ≤ orbitK hi s.K₀ s.K₁ * s.r := by
  unfold orbitK
  rw [add_mul]
  refine add_le_add H.err_bound ?_
  have ht : s.a ^ 2 = s.ε ^ (3:ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast s.pos.le]
    norm_num
  rw [ht]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.q_sq H.Dn)
    (Real.rpow_nonneg s.pos.le _)).trans H.cost.2.2.2.2

theorem mass : s.err + s.q ^ 2 * D * s.gMax ^ 2 ≤ orbitC hi s.K₀ s.K₁ D * s.ε ^ (2 : ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg s.pos.le _))
  rw [add_mul]
  refine add_le_add (H.err_lower_exp _ (by norm_num [rB, ηB])) ?_
  rw [Real.rpow_two, mul_assoc (4 * D), ← mul_pow, mul_assoc (2:ℝ)]
  have h : s.gMax ≤ 2 * (hi*s.ε) := mul_le_mul_of_nonneg_left H.upper (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_right H.q_sq H.Dn)
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) s.gp.le) h 2) (sq_nonneg _)
    (mul_nonneg (by norm_num) H.Dn)

theorem lip : 4 * s.err + (s.sqLip D + s.sqLip D) ≤
    orbitC hi s.K₀ s.K₁ D * s.ε ^ (5/2 : ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg s.pos.le _))
  rw [add_mul, mul_assoc 4]
  refine add_le_add (mul_le_mul_of_nonneg_left (H.err_lower_exp _ (by norm_num [rB,ηB])) (by norm_num)) ?_
  have h : s.gMax ≤ 2 * (hi*s.ε) := mul_le_mul_of_nonneg_left H.upper (by norm_num)
  have hgm : 0 ≤ s.gMax := mul_nonneg (by norm_num) s.gp.le
  have hq := mul_le_mul (mul_le_mul_of_nonneg_right H.q_sq H.Dn)
    (mul_le_mul_of_nonneg_left (add_le_add h h) s.ap.le)
    (mul_nonneg s.ap.le (add_nonneg hgm hgm)) (mul_nonneg (by norm_num) H.Dn)
  refine (add_le_add hq hq).trans_eq ?_
  rw [show (5/2:ℝ) = 3/2+1 by norm_num, Real.rpow_add s.pos, Real.rpow_one]
  unfold a
  ring

theorem budget {α : ℝ} (he : s.q - 1 = s.q ^ 2 * α * s.gbar) (hα : |α| ≤ D) (hb : s.bMax ≤ D) :
    s.Budget α D (orbitK hi s.K₀ s.K₁) (orbitC hi s.K₀ s.K₁ D) := by
  have hp := H.ep
  have hd := H.Dn
  refine ⟨H.rem, H.large, he, hα, hb, ?_, ?_, H.xsmall, H.mass, H.lip⟩
  · exact le_trans (by positivity) (le_max_left _ _)
  · unfold orbitK
    positivity

end RG.Scales
end
end ConformalPhi4.BMS
