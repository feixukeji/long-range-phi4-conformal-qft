import ConformalPhi4.BMSInsertionJet

/-! 插入的体估计。 -/
open Finset MeasureTheory
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

private theorem absorb_insert {g q J H a p : ℝ}
    (hg : 0 < g) (hq : 0 ≤ q) (hh : 1 ≤ H) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hj : J ≤ 2^8 * Real.exp (-(g/4) * q))
    (hb : p ≤ a * Real.exp (1/8 * g * q) * H) :
    J * (1+p) ≤ 2^8 * (1+a) * H := by
  have h₁ := Real.exp_le_one_iff.mpr (show -(g/4)*q ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hq)
  have h₂ : Real.exp (-(g/4)*q) * Real.exp (1/8*g*q) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hg.le hq]
  have hn := zero_le_one.trans hh
  calc
    _ ≤ (2:ℝ)^8 * Real.exp (-(g/4)*q) * (1+p) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ ≤ (2:ℝ)^8 * Real.exp (-(g/4)*q) * (1+a*Real.exp (1/8*g*q)*H) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity)
    _ = (2:ℝ)^8 * (Real.exp (-(g/4)*q) + a*H*(Real.exp (-(g/4)*q)*Real.exp (1/8*g*q))) := by ring
    _ ≤ (2:ℝ)^8 * (H + a*H) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (h₁.trans hh)
        (mul_le_of_le_one_right (mul_nonneg ha hn) h₂)) (by positivity)
    _ = _ := by ring

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
abbrev Plan.lam (P : Plan N) := (P.L:ℝ)^(-(7/10):ℝ)
abbrev Plan.T (P : Plan N) := insertCost P.c P.Gh

theorem Plan.T_ge (P : Plan N) : 1 ≤ P.T := by
  unfold T insertCost
  linarith [div_pos P.Ghp P.cp]

theorem Orbit.estT (O : Orbit P e) (he : P.A * e ≤ 1) (hv : P.coeff * e ≤ Real.log 2) :
    O.bulk.EstT P.lam P.T := by
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _,
    Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (by norm_num), P.T_ge,
    O.direction_scale, O.Q0, O.B1h, ?_, O.Vt0 hv⟩
  intro i Z hZ h8 W hw hw8 l hl φ f hf
  exact absorb_insert O.S.pos (sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
    (Real.one_le_exp (sum_nonneg fun x _ => div_nonneg (O.fldO.Q_nonneg x φ) (by norm_num)))
    (div_pos P.Ghp P.cp).le (apply_nonneg _ _)
    (O.decay he hZ h8 hw φ f hf) (O.field_insert hZ h8 hw8 hl φ)

end
end ConformalPhi4.BMS
