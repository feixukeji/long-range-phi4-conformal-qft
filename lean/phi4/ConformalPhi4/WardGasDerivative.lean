import ConformalPhi4.WardGasVelocity
import ConformalPhi4.WardBulkAssembly

/-! At every actual layer the derivative in physical box coordinates
is exactly the sum of the single insertions, before averaging. -/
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
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} {y : Blk} {n : ℕ} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open Ins Polymer Cluster Extraction
variable {Λ : Finset Blk} (hΛ : Level Λ)

def gasCurve (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (Λ : Finset Blk)
    (φ : Sm) (x : A.Tangent) (z : ℂ) :=
  gasOn (Tch P.L) Λ (variedCell A g m n φ x z) (variedActivity A g m n φ x z)

def actualCell (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (i : Blk) :=
  A.physicalWeight g m n i (restrictSmooth A.S.rg.σ A.S.rg.hσ {i} φ)

def gasVariation (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (Λ : Finset Blk)
    (φ : Sm) (x : A.Tangent) :=
  ∑ i ∈ Λ, insertOne (Tch P.L) Λ (actualCell A g m n φ)
    (evaluated A φ (A.bulkInput g m n)) (evaluated A φ (blockData A g m n i x))

lemma variedCell_zero (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent) :
    variedCell A g m n φ x 0 = actualCell A g m n φ := by
  funext i; simp only [variedCell,zero_mul,add_zero]; rfl

lemma gasCurve_zero (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent) :
    gasCurve A g m n Λ φ x 0 =
      gasOn (Tch P.L) Λ (actualCell A g m n φ) (evaluated A φ (A.bulkInput g m n)) := by
  rw [gasCurve,varied_zero,variedCell_zero]

include H hΛ in
theorem Critical.gas_derivative (n : ℕ) (φ : Sm) (x : A.Tangent) :
    HasDerivAt (gasCurve A g m n Λ φ x) (gasVariation A g m n Λ φ x) 0 := by
  have h := BulkGas.derivative (tch_refl P.odd.pos) (fun _ _ => tch_symm)
    (cellVelocity A g m n φ x) (evaluated A φ (dotK A g m n x))
    (variedCell A g m n φ x) (variedActivity A g m n φ x) (Λ := Λ)
    (fun i _ => varied_cell_deriv A g m n φ x i)
    (fun Y hY _ => H.varied_activity_deriv n φ x (X := Y) (fun i hi => hΛ i (hY hi)))
  apply h.congr_deriv
  rw [gasVariation,variedCell_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun Y hY => ?_
  rw [block_eval A g m n φ x i (mem_powerset.mp hY),varied_zero]

include hΛ in
theorem Frame.gas_derivative {C B : ℝ} (F : Frame A g m C B) (n : ℕ) (φ : Sm) :
    HasDerivAt (gasCurve A g m n Λ φ (F.velocity n))
      (gasVariation A g m n Λ φ
        (it F.critical.tangent n (initialTangent F.critical F.small))) 0 := by
  rw [← Frame.velocity_eq]
  exact F.critical.gas_derivative hΛ n φ _

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
