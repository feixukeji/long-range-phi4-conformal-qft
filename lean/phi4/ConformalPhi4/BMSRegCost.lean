import ConformalPhi4.BMSThresholds

/-! 统一的正则块指数上界。在所有小量阈值之前选择 C₁。 -/
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt
noncomputable section

private theorem cup_cap {A h : ℝ} (ha : 0 ≤ A) (hh : 1 ≤ h) :
    FSp.Cup A A 0 A 1 h ≤ 138 * (A*h^4) := by
  have ht : h^2 ≤ h^4 := pow_le_pow_right₀ hh (by decide : 2 ≤ 4)
  have h₁ : 1 ≤ h^4 := one_le_pow₀ hh
  unfold FSp.Cup
  linarith only [mul_le_mul_of_nonneg_left ht ha,mul_le_mul_of_nonneg_left h₁ ha,ha]

private theorem reg_cap {h A a M C : ℝ} (hh : 1 ≤ h) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hc : A*h^4 ≤ C) :
    10 * A * (a*h+M)^4 + FSp.Cup A A 0 A 1 h ≤ (10*(a+|M|)^4+138)*C := by
  have h₁ : |a*h + M| ≤ (a+|M|)*h := by
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) hh))
    rw [abs_of_nonneg (mul_nonneg ha (zero_le_one.trans hh))]
  have h₂ : (a*h+M)^4 ≤ ((a+|M|)*h)^4 := by
    simpa only [Even.pow_abs (by decide : Even 4)] using
      pow_le_pow_left₀ (abs_nonneg _) h₁ 4
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 10*A))
    (cup_cap hA hh)) ?_
  rw [mul_pow]
  calc
    _ = (10*(a+|M|)^4+138)*(A*h^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

namespace Thresholds
variable (B : Thresholds P)

def cost1 := (CG P.L 6 + CR (n1 N.r) (SD.Ce 6) P.L 6)*B.r
def cost4 (P : Plan N) := C4 (CZ (n1 N.r) (SD.Ce 6) P.L 6) P.L
def regQ := CNw (n1 N.r) (SD.Ce 6) P.L 6 * B.r
def regM := CA P.L 6 * B.r + B.cost1
def C₁ := max 1 (Real.exp (P.κ * ((mi 6).card * B.regQ^2)) *
  (2 * Real.exp ((10*(B.a + |B.regM|)^4+138) * (P.coeff / N.lo * P.c^4))))

theorem C₁_ge : 1 ≤ B.C₁ := le_max_left _ _

variable (S : Stage P e)

theorem c1_eq : c1 (B.data S) = B.cost1 := by
  change (CG P.L 6 + CR (n1 S.D.ρ) (SD.Ce 6) P.L 6)*B.r = _
  rw [S.M.rho]
  rfl

theorem c4_eq : c4 (B.data S) = cost4 P := by
  change C4 (CZ (n1 S.D.ρ) (SD.Ce 6) P.L 6) P.L = _
  rw [S.M.rho]
  rfl

theorem power_cap : P.coeff * e * S.rg.h ^ 4 ≤ P.coeff / N.lo * P.c ^ 4 := by
  have hh : S.rg.h ^ 4 * S.gbar = P.c^4 := by
    simpa only [one_mul,one_pow] using! amplitude_fourth S.pos 1 P.c
  nth_rw 1 [← hh]
  have hl : P.coeff * e ≤ (P.coeff / N.lo) * S.gbar := by
    calc
      _ = (P.coeff / N.lo) * (N.lo * e) := by
        rw [← mul_assoc,div_mul_cancel₀ _ N.lo_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left S.lower (div_nonneg P.coeff_pos.le N.lo_pos.le)
  exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ S.rg.h^4)).trans_eq (by ring)

theorem hC : CReg S.par (P.coeff*e) (s1 (B.data S) + c1 (B.data S))
    (CNw (n1 (B.data S).D.ρ) (SD.Ce (B.data S).N) (B.data S).L (B.data S).N * (B.data S).ϱ) ≤ B.C₁ := by
  have he : s1 (B.data S) + c1 (B.data S) = B.a*S.rg.h + B.regM := by
    rw [B.c1_eq,s1,add_assoc]
    rfl
  have hq : CNw (n1 (B.data S).D.ρ) (SD.Ce (B.data S).N) (B.data S).L (B.data S).N *
      (B.data S).ϱ = B.regQ := by
    change CNw (n1 S.D.ρ) (SD.Ce 6) P.L 6 * B.r = _
    rw [S.M.rho]
    rfl
  rw [he,hq,CReg]
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (reg_cap (le_trans (by norm_num) S.width) B.ap.le
      (mul_nonneg P.coeff_pos.le S.sm.range.1.le) (power_cap S))) (by norm_num)) (Real.exp_pos _).le

end Thresholds
end
end ConformalPhi4.BMS
