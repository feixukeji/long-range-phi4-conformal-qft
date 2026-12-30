import ConformalPhi4.WardBulkCone
import ConformalPhi4.WardSpectralFamily

/-! The nonautonomous sequence of actual physical derivatives on an
autonomous critical trajectory, and the mass drift in physical units. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy

abbrev Stable (A : D.Dynamics P ε) := ℝ × A.S.rg.Rem
abbrev Tangent (A : D.Dynamics P ε) := ℝ × A.Stable

def bulkRate (P : Plan N) := (P.L:ℝ)^(3/2:ℝ)/2
def bulkError (P : Plan N) (ε : ℝ) :=
  max (4*P.K) P.C * (P.L:ℝ)^(3/2:ℝ) * ε^(1/2+1/64:ℝ)
def bulkDrift (P : Plan N) (ε : ℝ) := (4*P.K+1)*ε^(11/4-1/64:ℝ)

lemma bulk_traces (A : D.Dynamics P ε) : A.S.rg.Traces :=
  ⟨A.radius_pos,P.κp.le,fun X hX => A.trace_bound hX.2⟩

namespace Critical
variable (H : A.Critical g m)

def variation (i : ℕ) : RG.Variation A.J (A.path g m i) P.K P.C :=
  Classical.choice (RG.Shell.first_variation (show A.S.rg.size (A.path g m i) ≤ 1/4
    from H.1 i) A.J A.budget (bulk_traces A))

def forget {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : RG.DMap E E) :
    Module.End ℝ E := d.toLinearMap

def tangent (i : ℕ) : Module.End ℝ A.Tangent := forget (H.variation i).map

theorem derivative (i : ℕ) :
    RG.DAt (fun x => A.S.rg.boxOut (A.J.flow.f (A.S.rg.vary (A.path g m i) x)))
      (H.variation i).map := (H.variation i).derivative

theorem tangent_hyp :
    Hyp H.tangent (fun _ => A.S.rg.lam) (1-ε) (bulkError P ε) (bulkRate P) := by
  refine ⟨by linarith [A.small.half],by linarith [A.small.pos],
    one_lt_two.trans_le (RG.expansion_big A.budget),
    fun _ => RG.expansion_gap A.budget A.small,?_,?_⟩
  · exact fun i x => RG.Variation.contract A.budget A.small (H.variation i) x
  exact fun i x => RG.Variation.expand_mass A.budget (H.variation i) x

theorem drift (i : ℕ) (x : A.Tangent) (hx : ‖x.2‖ ≤ |x.1|) :
    A.S.rg.nonmass (H.tangent i x) ≤ A.S.rg.nonmass x + bulkDrift P ε * |x.1| :=
  RG.Variation.drift A.budget A.small (H.variation i) x hx

theorem nonmass_zero (A : D.Dynamics P ε) : A.S.rg.nonmass (e A.Stable) = 0 := by
  change A.S.rg.a * |(0:ℝ)| + A.S.rg.r * ‖(0 : A.S.rg.Rem)‖ = 0
  erw [abs_zero,norm_zero,mul_zero,mul_zero,zero_add]

lemma drift_nonneg (A : D.Dynamics P ε) : 0 ≤ bulkDrift P ε := by
  have := A.budget.Knn
  have hp : 0 < ε := A.small.pos
  unfold bulkDrift; positivity

theorem drift_separation (A : D.Dynamics P ε) :
    bulkDrift P ε + bulkDrift P ε ≤ bulkDrift P ε * bulkRate P := by
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (RG.expansion_big A.budget) (drift_nonneg A)

theorem drift_scale (A : D.Dynamics P ε) :
    bulkDrift P ε = A.S.rg.b * ((4*P.K+1)*ε^(3/4:ℝ)) := by
  change (4*P.K+1)*ε^(11/4-1/64:ℝ) = ε^(2-1/64:ℝ) * _
  rw [mul_left_comm (ε^_),← Real.rpow_add A.small.pos]
  norm_num

end Critical
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
