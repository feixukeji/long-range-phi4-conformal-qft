import ConformalPhi4.WardNeutralBound

/-! A change of the scalar coordinate with an exact equality in the
space of activities. No evaluation is applied between successive steps. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}
open Volume

def tracePath (n : ℕ) (q : ℕ → Module.End ℝ A.RealV) (v : A.RealV) :
    ℕ → ℝ × A.RealV
  | 0 => (0,v)
  | i+1 =>
    let p := tracePath n q v i
    (p.1 + F.relative n i p.2, F.projected n i p.2 + q i (p.1 • F.neutral n i + p.2))

variable (n : ℕ) (q : ℕ → Module.End ℝ A.RealV) (v : A.RealV)

def restore (i : ℕ) : A.RealV :=
  (F.tracePath n q v i).1 • F.neutral n i + (F.tracePath n q v i).2

lemma trace_zero : F.restore n q v 0 = v := by
  simp [restore,tracePath]

lemma trace_scalar (i : ℕ) :
    (F.tracePath n q v (i+1)).1 - (F.tracePath n q v i).1 =
      F.relative n i (F.tracePath n q v i).2 := by
  rw [tracePath]; exact add_sub_cancel_left _ _

lemma trace_rest (i : ℕ) :
    (F.tracePath n q v (i+1)).2 =
      F.projected n i (F.tracePath n q v i).2 + q i (F.restore n q v i) := by
  rw [tracePath]; rfl

lemma restore_linear {X : Type} [AddCommGroup X] [Module ℝ X]
    (L R : Module.End ℝ X) (v u : X) (a b : ℝ) :
    (a+b) • L u + ((L v - b • L u) + R (a • u + v)) =
      L (a • u + v) + R (a • u + v) := by
  rw [add_smul,map_add L,map_smul L]; abel

theorem restore_succ (i : ℕ) :
    F.restore n q v (i+1) = F.freeR (n+i) (F.restore n q v i) + q i (F.restore n q v i) := by
  rw [restore,F.trace_rest,projected_eq,neutral_step]
  have h : (F.tracePath n q v (i+1)).1 = (F.tracePath n q v i).1 + F.relative n i (F.tracePath n q v i).2 := by rw [tracePath]
  rw [h]
  exact restore_linear (X := A.RealV) (F.freeR (n+i)) (q i) (F.tracePath n q v i).2
    (F.neutral n i) (F.tracePath n q v i).1 (F.relative n i (F.tracePath n q v i).2)

variable {b : ℝ} {j : E3 → ℝ}
  (Q : ∀ i, Change F (n+i) (Initial.sourceAt P.L (scalingDimension ε) j i) b)

theorem restore_eq (i : ℕ) :
    (F.restore n (fun i => (Q i).map) v i).val.val =
      Initial.propagate A g m n j v.val.val i := by
  induction i with
  | zero => rw [trace_zero,Initial.propagate]
  | succ i ih =>
    rw [restore_succ,Initial.propagate,(Q i).formula,ih]
    rfl

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
