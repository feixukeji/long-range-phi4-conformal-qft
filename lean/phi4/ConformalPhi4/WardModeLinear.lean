import ConformalPhi4.WardModeWick

/-! The triangular construction of the coefficients is linear at fixed
potential, including the quartic coefficient taken after the second subtraction. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} 
open Spatial FSp
variable {f g u V : Field σ hσ X → ℂ} {a b : ℂ}
local notation "VX" => Field σ hσ X

def Comb (a b : ℂ) (u f g : VX → ℂ) : Prop := ∀ x, u x = a*f x + b*g x

namespace Comb
variable (h : Comb a b u f g) (hf : Regular f) (hg : Regular g)
include h

theorem match_zero (V : VX → ℂ) :
    matchZero u V = a * matchZero f V + b * matchZero g V := by
  simp only [matchZero,h 0]; ring

theorem rest (V : VX → ℂ) :
    Comb a b (residual u V) (residual f V) (residual g V) := by
  intro x
  simp only [residual,h x,h.match_zero]; ring

include hf hg

theorem jet {j : ℕ} (hj : j ≤ 9) (v : Fin j → VX) :
    iteratedFDeriv ℝ j u 0 v =
      a * iteratedFDeriv ℝ j f 0 v + b * iteratedFDeriv ℝ j g 0 v := by
  have he : u = (fun x => a • f x) + (fun x => b • g x) := funext h
  have h₁ : ContDiffAt ℝ j f 0 := ((smooth_regular hf).of_le (by exact_mod_cast hj)).contDiffAt
  have h₂ : ContDiffAt ℝ j g 0 := ((smooth_regular hg).of_le (by exact_mod_cast hj)).contDiffAt
  have h₃ : ContDiffAt ℝ j (fun x => a • f x) 0 := (contDiffAt_const (c := a)).smul h₁
  have h₄ : ContDiffAt ℝ j (fun x => b • g x) 0 := (contDiffAt_const (c := b)).smul h₂
  rw [he,iteratedFDeriv_add_apply h₃ h₄,iteratedFDeriv_const_smul_apply' (a := a) h₁,
    iteratedFDeriv_const_smul_apply' (a := b) h₂]
  rfl

theorem first (V : VX → ℂ) :
    firstCoef u V = a * firstCoef f V + b * firstCoef g V := by
  have h₁ := h.jet hf hg (by decide : 1 ≤ 9) (fun _ => Spatial.one σ hσ X)
  simp only [iteratedFDeriv_one_apply] at h₁
  simp only [firstCoef,h₁]; ring

theorem second (V : VX → ℂ) :
    secondCoef u V = a * secondCoef f V + b * secondCoef g V := by
  have h₁ := h.jet hf hg (by decide : 2 ≤ 9) (fun _ => Spatial.one σ hσ X)
  simp only [secondCoef,Projection.diag,h₁]; ring

theorem cross (V : VX → ℂ) (z : E3) (i : Fin 3) :
    crossCoef z u V i = a * crossCoef z f V i + b * crossCoef z g V i := by
  have h₁ := h.jet hf hg (by decide : 2 ≤ 9) ![Spatial.one σ hσ X,axis σ hσ X z i]
  simp only [second_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h₁
  simp only [crossCoef,h₁]; ring

theorem fourth (V : VX → ℂ) :
    fourthCoef u V = a * fourthCoef f V + b * fourthCoef g V := by
  have h₁ := h.jet hf hg (by decide : 4 ≤ 9) (fun _ => Spatial.one σ hσ X)
  simp only [fourthCoef,Projection.diag,h₁]; ring

theorem quad (V : VX → ℂ) (x : X) {z : E3} (hz : z ∈ cube x.val.pos) :
    Comb a b (quadratic x hz u V) (quadratic x hz f V) (quadratic x hz g V) := by
  intro φ
  simp only [quadratic,h.second hf hg,h.cross hf hg,Fin.sum_univ_three]
  ring

theorem stage (hV : Regular V) (x : X) {z : E3} (hz : z ∈ cube x.val.pos) :
    Comb a b (afterTwo x hz u V) (afterTwo x hz f V) (afterTwo x hz g V) := by
  have hq := (h.rest V).quad (residual_regular hf hV) (residual_regular hg hV) V x hz
  intro φ
  rw [afterTwo,afterTwo,afterTwo,peel,peel,peel,hq φ,h.rest V φ]
  ring

theorem last (hV : Regular V) (B : TraceBound σ hσ X) :
    lastCoef V u = a * lastCoef V f + b * lastCoef V g := by
  unfold lastCoef
  split_ifs with h₀
  · exact (h.stage hf hg hV ⟨Δ₀,h₀⟩ origin_cube).fourth
      (stages_regular _ _ B hf hV).1 (stages_regular _ _ B hg hV).1 _
  · ring

end Comb

end
end ConformalPhi4.BMS.Projection
