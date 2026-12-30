import ConformalPhi4.WardFrameColumns

/-! Only the constants selected before L occur in the limiting gaps. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Dynamics Abstract
open scoped Topology

def Scope (L M Q R : ℝ) : Prop :=
  8*M ≤ L^5 ∧
  2*Q*L^(-(3*(3/4:ℝ))) < L^(-3*(3/4:ℝ)+2*η) ∧
  2*R*L^(-(2*(3/4:ℝ)+2)) < L^(-(7/2:ℝ)+2*η) ∧
  L^(-3*(3/4:ℝ)+2*η) < L^(-(3/4:ℝ))/8 ∧
  L^(-(7/2:ℝ)+2*η) < L^(-4*(3/4:ℝ))/8 ∧
  2*L^(-4*(3/4:ℝ)) < L^(-2*(3/4:ℝ))/8

lemma less_power (K a b : ℝ) (hab : a < b) :
    ∀ᶠ L : ℕ in atTop, K * (L:ℝ)^a < (L:ℝ)^b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop K),
    eventually_gt_atTop (0:ℕ)] with L h hl
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  change K < (L:ℝ)^(b-a) at h
  exact (mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hp a)).trans_eq
    (by rw [← Real.rpow_add hp,sub_add_cancel])

lemma scope_large (M Q R : ℝ) : ∀ᶠ L : ℕ in atTop, Scope L M Q R := by
  filter_upwards [
    less_power (8*M) 0 5 (by norm_num),
    less_power (2*Q) (-(3*(3/4))) (-3*(3/4)+2*η) (by norm_num [η]),
    less_power (2*R) (-(2*(3/4)+2)) (-(7/2)+2*η) (by norm_num [η]),
    less_power 8 (-3*(3/4)+2*η) (-(3/4)) (by norm_num [η]),
    less_power 8 (-(7/2)+2*η) (-4*(3/4)) (by norm_num [η]),
    less_power 16 (-4*(3/4)) (-2*(3/4)) (by norm_num)] with L h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,h₂,h₃,by linarith only [h₄],by linarith only [h₅],by linarith only [h₆]⟩
  have he : (L:ℝ)^(5:ℝ) = (L:ℝ)^5 := by norm_cast
  rw [Real.rpow_zero,mul_one,he] at h₁
  exact h₁.le

def Wide (P : Plan N) := Scope P.L (modePrice N.K₁ P.K₀)
  (Volume.oddPrice P.c P.G P.K₀) (Volume.evenPrice P.c P.G P.K₀)

lemma Wide.small (hw : Wide P) : coordSmall P := hw.1

end
end ConformalPhi4.Flow.FC.DCutoff
