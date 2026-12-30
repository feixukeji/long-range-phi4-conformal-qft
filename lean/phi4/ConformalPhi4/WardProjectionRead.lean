import ConformalPhi4.WardMobileRuns

/-! A projected point and the unprojected point give the same reading
if the latter kills every freely propagated unit. The condition is
on the whole reading, including its source displacement. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)

def pointFlow (v : A.RealV) : ℕ → A.RealV
  | 0 => v
  | i+1 => F.freeR i (pointFlow v i)

theorem pointFlow_eq (v : A.RealV) (i : ℕ) :
    (F.pointFlow v i).val.val = propagate A g m 0 0 v.val.val i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pointFlow,F.free_formula,ih,propagate,source_empty,zero_add,rename_apply]

variable {F}

theorem Track.project_read (q : Track F 0 odd) (n : ℕ) (L : A.RealV → ℝ)
    (ha : ∀ v w c, L (v + c • w) = L v + c * L w)
    (hz : ∀ i j, i+j = n → L (F.neutral i j) = 0) :
    L (q.v n) = L (F.pointFlow (q.v 0) n) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h₀ : L (F.unitR (n+1)) = 0 := hz (n+1) 0 rfl
    have h₁ := q.step n
    rw [zero_add] at h₁
    have h₂ := congrArg L h₁
    rw [ha,h₀,mul_zero,add_zero] at h₂
    have h₃ (i j : ℕ) (h : i+j = n) : L (F.freeR n (F.neutral i j)) = 0 := by
      subst n
      rw [← neutral_step]
      exact hz _ _ rfl
    rw [pointFlow,← h₂]
    apply ih (fun u => L (F.freeR n u)) _ h₃
    intro v w c
    rw [map_add,map_smul,ha]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
