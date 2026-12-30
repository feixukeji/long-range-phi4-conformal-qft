import ConformalPhi4.WardBlockIncoming

/-! Cancellation of the derivative of the vacuum at fixed period.
The two densities are evaluated on the same perturbed trajectory. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) normalizedSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (F : Dynamics.Frame A g m C B) (room : MarkRoom A) (rt : TerminalRoom A)
    (hε : P.A*ε ≤ P.cL)

def updatedDensity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (φ : Sm) (t : ℝ) :=
  let p := layerPath A g m k x t
  stateDensity A (A.J.flow.f p) (updateAt A g m k x t) a φ

lemma updatedDensity_zero (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (φ : Sm) :
    updatedDensity A g m k x a φ 0 = density₀ a A g m (k+1) φ := by
  rw [updatedDensity,layerPath_zero,stateDensity,updateAt_zero,
    show A.J.flow.f (A.path g m k) = A.path g m (k+1) from (Function.iterate_succ_apply' ..).symm]
  rfl

lemma ratio_vacuum (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (φ : Sm) (t : ℝ) :
    evolvedDensity A g m k x a φ t / evolvedDensity A g m k x a 0 t =
      updatedDensity A g m k x a φ t / updatedDensity A g m k x a 0 t := by
  have hn : vacuum a A g m k ≠ 0 := Slice.total_ne _
  have hp : stateVac A a (layerPath A g m k x t) ≠ 0 := Slice.total_ne _
  rw [evolvedDensity,evolvedDensity,div_div_div_cancel_right₀ hn,patchDensity,patchDensity,
    mul_div_mul_left _ _ hp]
  rfl

def normalizedMark (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    (a : ℕ) [NeZero a] (φ : Sm) (w : Activities a) :=
  let Z := density₀ a A g m k
  let Z' := density₁ a A g m k 0 w
  (Z' φ * Z 0 - Z φ * Z' 0) / Z 0 ^ 2

include F ha hx hφ room rt hε in
theorem normalized_derivative (k : ℕ) :
    HasDerivAt (fun t => updatedDensity A g m k x a φ t / updatedDensity A g m k x a 0 t)
      (∑ i : Site (a*P.L), normalizedMark A g m (k+1) a φ
        (torusOne a A g m k 0 (inputMark A g m k x i))) 0 := by
  have hd := evolvedDensity_derivative (F := F) hx ha hφ room hε k
  have hz := evolvedDensity_derivative (F := F) hx ha (periodic_zero a) room hε k
  have hn : evolvedDensity A g m k x a 0 0 ≠ 0 := by
    rw [evolvedDensity_zero]
    exact terminal_ne rt F.critical _ ha
  have h := hd.div hz hn
  rw [evolvedDensity_zero,evolvedDensity_zero] at h
  simp_rw [← ratio_vacuum]
  refine h.congr_deriv ?_
  simp only [shellMarks,normalizedMark,sum_mul,mul_sum,← sum_sub_distrib,sum_div]

include F ha hx hφ room rt hε in
/-- Any differentiable choice of the outgoing gas representative
yields the same subtracted derivative in this finite comparison. -/
theorem finite_balance (k : ℕ) {w : Sequence}
    (hd : ∀ ψ ∈ periodicSet a, HasDerivAt (updatedDensity A g m k x a ψ)
      (torusSum A g m (k+1) (F.critical.tangent k x) w ψ a) 0) :
    (∑ i : Site (a*P.L), normalizedMark A g m (k+1) a φ
      (torusOne a A g m k 0 (inputMark A g m k x i))) =
    ∑ j : Site a, normalizedMark A g m (k+1) a φ
      (torusDerivative A g m (k+1) (sectionCell j) (F.critical.tangent k x) w a) := by
  have hn : updatedDensity A g m k x a 0 0 ≠ 0 := by
    rw [updatedDensity_zero]
    exact terminal_ne rt F.critical _ ha
  have h := (hd _ hφ).div (hd _ (periodic_zero a)) hn
  rw [updatedDensity_zero,updatedDensity_zero] at h
  refine (normalized_derivative (F := F) hx ha hφ room rt hε k).unique (h.congr_deriv ?_)
  simp only [torusSum,normalizedMark,sum_mul,mul_sum,← sum_sub_distrib,sum_div]

end
end ConformalPhi4.Volume
