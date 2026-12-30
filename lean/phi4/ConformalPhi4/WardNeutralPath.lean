import ConformalPhi4.WardNeutralSize

/-! Use the exact freely propagated unit for a fixed initial scale.
Each of its terminal evaluations is one by the zero-source comparison. -/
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

def Normalized (A : D.Dynamics P ε) (g m : ℝ) : Prop :=
  ∀ n i, (terminal A g m (n+i) (Initial.propagate A g m n 0 (unitMark A g m n {Δ₀}) i)).re = 1

def neutral (n : ℕ) : ℕ → A.RealV
  | 0 => F.unitR n
  | i+1 => F.freeR (n+i) (neutral n i)

theorem neutral_step (n i : ℕ) : F.neutral n (i+1) = F.freeR (n+i) (F.neutral n i) :=
  by rw [neutral]

theorem neutral_even (n i : ℕ) : A.realEven (F.neutral n i) = F.neutral n i := by
  induction i with
  | zero => rw [neutral,F.unitR_even]
  | succ i ih => rw [F.neutral_step,← F.free_parity,ih]

lemma source_zero (P : Plan N) (ε : ℝ) (i : ℕ) : Initial.sourceAt P.L (scalingDimension ε) 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Initial.sourceAt_succ,ih]
    funext x
    simp [BoxStep.nextSource]

lemma neutral_eq (n i : ℕ) :
    (F.neutral n i).val.val = Initial.propagate A g m n 0 (unitMark A g m n {Δ₀}) i := by
  induction i with
  | zero => rw [neutral,F.unit_data,Initial.propagate]
  | succ i ih =>
    rw [F.neutral_step,F.free_formula,Initial.propagate,source_zero,ih]
    rfl

lemma neutral_value (h : Normalized A g m) (n i : ℕ)
    {hw : EndBound (hole A g m (n+i))} :
    terminalMap A hw (F.neutral n i) = 1 := by
  change (terminal A g m (n+i) (F.neutral n i).val.val).re = 1
  rw [F.neutral_eq]; exact h n i

include F in
theorem neutral_residue (I : EndPoint.Input A g m) (cuts : Cuts A g m)
    (h : Normalized A g m) (n i : ℕ) :
    blockCost P * |F.scalarR (n+i) (F.neutral n i) - 1| ≤
      2 * Anchored.size (F.restR (n+i) (F.neutral n i)).val := by
  let V := terminalMap A (I.bound (n+i+1))
  have hv : V (F.freeR (n+i) (F.neutral n i)) = 1 := by
    rw [← F.neutral_step]; exact F.neutral_value h n (i+1)
  have hu : V (F.unitR (n+i+1)) = 1 := F.eval_unit I cuts _
  rw [F.identityR,map_add,map_smul,hu,smul_eq_mul,mul_one] at hv
  have he : F.scalarR (n+i) (F.neutral n i) - 1 =
      -V (F.restR (n+i) (F.neutral n i)) := by linarith only [hv]
  rw [he,abs_neg]
  exact F.block_read (I.bound _) _

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
