import ConformalPhi4.WardBlockCounter

/-! The outgoing gas has the incoming derivative less an explicit
scalar multiple of the unmarked density. -/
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
local instance (priority := high) vacVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)


def vacuumPath (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (t : ℝ) :=
  stateVac A a (layerPath A g m k x t)

omit [NeZero P.L] in
lemma vacuumPath_zero (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] :
    vacuumPath A g m k x a 0 = vacuum a A g m k := by
  rw [vacuumPath,layerPath_zero,← stateVac_eq A a _ 0]
  exact vacuum_eq A g m k _

include hc hx in
omit [NeZero P.L] in
theorem vacuum_diff (k : ℕ) : Differentiable ℝ (vacuumPath A g m k x a) := by
  have hh (W : Finset (Site a)) (i : Site a) :
      Differentiable ℝ (fun t => (stateSlice a A (layerPath A g m k x t) 0).F₀ W i) := by
    let z := lifted 1 (rep i) W
    let y := block 1 (rep i)
    have h := (counter_zero_entire hc k hx z y).restrictScalars ℝ
    have ht := h.comp Complex.ofRealCLM.differentiable
    simp only [Function.comp_def,Complex.ofRealCLM_apply,disk_real] at ht
    exact ht
  unfold vacuumPath stateVac Slice.total Slice.vac
  exact Differentiable.fun_finsetProd fun i _ =>
    Differentiable.fun_finsetProd fun W _ => (hh W i).cexp

def vacuumVelocity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] :=
  deriv (vacuumPath A g m k x a) 0 / vacuum a A g m k

variable (F : Dynamics.Frame A g m C B) (room : MarkRoom A) (hε : P.A*ε ≤ P.cL)
include F ha hx hφ room hε in
theorem outgoing_derivative (k : ℕ) :
    HasDerivAt (updatedDensity A g m k x a φ)
      (shellMarks A g m k x a φ -
        vacuumVelocity A g m k x a * density₀ a A g m (k+1) φ) 0 := by
  let u := vacuumPath A g m k x a
  let v := evolvedDensity A g m k x a φ
  have hn : vacuum a A g m k ≠ 0 := Slice.total_ne _
  have hu : u 0 = vacuum a A g m k := vacuumPath_zero ..
  have hv : v 0 = density₀ a A g m (k+1) φ := evolvedDensity_zero ..
  have he : updatedDensity A g m k x a φ = fun t => v t * vacuum a A g m k / u t := by
    funext t
    have hp : u t ≠ 0 := Slice.total_ne _
    change _ = (u t * updatedDensity A g m k x a φ t / vacuum a A g m k) * _ / _
    rw [div_mul_cancel₀ _ hn,mul_div_cancel_left₀ _ hp]
  have ht : HasDerivAt v (shellMarks A g m k x a φ) 0 :=
    evolvedDensity_derivative (F := F) hx ha hφ room hε k
  have hd : HasDerivAt u (deriv u 0) 0 := (vacuum_diff F.critical hx k 0).hasDerivAt
  rw [he]
  refine ((ht.mul_const _).fun_div hd (hu.symm ▸ hn)).congr_deriv ?_
  rw [hu,hv,vacuumVelocity]
  unfold u
  field_simp

end
end ConformalPhi4.Volume
