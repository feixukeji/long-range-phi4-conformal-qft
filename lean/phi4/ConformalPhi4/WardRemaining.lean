import ConformalPhi4.WardSourceTail
import ConformalPhi4.WardHoleJoin

/-! The remaining integrations of a merged mark define a linear
functional. Values refer to the actual normalized terminal sums. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
variable (hj : Ward1.BC j) (ht : mass j ≤ T)
open BoxStep

lemma propagate_first (A : D.Dynamics P ε) (g m : ℝ) (n i : ℕ) (j : E3 → ℝ) (w : Data A) :
    propagate A g m n j w (i+1) = propagate A g m (n+1)
      (nextSource P.L (scalingDimension ε) j) (toFineLayer P.L (oneMark A g m n j w)) i := by
  rw [Nat.add_comm i 1,← propagate_add A g m n j w 1 i]
  rfl

include F hu hs hT hj ht in
theorem propagate_linear (n i : ℕ) :
    ∃ f : Module.End ℝ A.RealV,
      ∀ v, (f v).val.val = propagate A g m n j v.val.val i := by
  have hm : mass j ≤ T * Abstract.shell P.L (scalingDimension ε)^0 := by simpa
  induction i with
  | zero => exact ⟨LinearMap.id,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨Q⟩ := F.source_path hT hm hu.source hs hj n i
    refine ⟨(F.freeR (n+i) + Q.map).comp f,fun v => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.add_apply,Q.formula,hf,propagate]; rfl

include F I hu hs hT hj ht in
theorem remaining (n i : ℕ) :
    ∃ R : A.RealV →ₗ[ℝ] ℝ, ∀ v, R v = result A g m n i j v := by
  obtain ⟨f,hf⟩ := F.propagate_linear hu hs hT hj ht n i
  refine ⟨(terminalMap A (I.bound (n+i))).comp f,fun v => ?_⟩
  rw [result,← hf]; rfl

lemma result_step {b : ℝ} (Q : Change F k j b) (i : ℕ) (v : A.RealV) :
    result A g m k (i+1) j v =
      result A g m (k+1) i (nextSource P.L (scalingDimension ε) j) (F.freeR k v + Q.map v) := by
  rw [result,result,propagate_first,Q.formula,show k+(i+1) = k+1+i by omega]

lemma result_zero (k : ℕ) (j : E3 → ℝ) (v : A.RealV) :
    result A g m k 0 j v = readReal g m k v := rfl

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
