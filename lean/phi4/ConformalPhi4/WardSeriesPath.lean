import ConformalPhi4.WardRemaining
import ConformalPhi4.WardPointTerminal

/-! Expand the actual pair integration at its first collision. The two
incoming fields may have different anchors. -/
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
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)

def pairRead (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    ℕ → (E3 → ℝ) → Data A → Data A → ℂ
  | 0, _, u, v => endpointPair A g m n u v
  | l+1, j, u, v =>
    let p := nextSource P.L (scalingDimension ε) j
    pairRead A g m (n+1) l p
      (toFineLayer P.L (oneMark A g m n j u)) (toFineLayer P.L (oneMark A g m n 0 v)) +
      terminal A g m (n+1+l) (propagate A g m (n+1) p (toFineLayer P.L (merge A g m n j u v)) l)

def collision (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (u v : Data A) (i : ℕ) :=
  toFineLayer P.L (merge A g m (n+i) (sourceAt P.L (scalingDimension ε) j i)
    (propagate A g m n j u i) (propagate A g m n 0 v i))

lemma source_first (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) :
    sourceAt L Δ j (i+1) = sourceAt L Δ (nextSource L Δ j) i :=
  Function.iterate_succ_apply ..

lemma propagate_zero (A : D.Dynamics P ε) (g m : ℝ) (n i : ℕ) (w : Data A) :
    propagate A g m n 0 w (i+1) = propagate A g m (n+1) 0
      (toFineLayer P.L (oneMark A g m n 0 w)) i := by
  rw [propagate_first,show nextSource P.L (scalingDimension ε) 0 = 0 by ext; simp [nextSource]]

theorem pair_expansion (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) (u v : Data A) :
    pairRead A g m n l j u v = endpointPair A g m (n+l)
      (propagate A g m n j u l) (propagate A g m n 0 v l) +
    ∑ i ∈ range l, terminal A g m (n+l)
      (propagate A g m (n+i+1) (sourceAt P.L (scalingDimension ε) j (i+1))
        (collision A g m n j u v i) (l-i-1)) := by
  induction l generalizing n j u v with
  | zero => simp [pairRead,propagate]
  | succ l ih =>
    rw [pairRead,ih,sum_range_succ',← add_assoc,show n+(l+1)=n+1+l by omega,
      propagate_first A g m n _ j,propagate_zero,Nat.sub_zero,Nat.add_sub_cancel]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)) rfl
    rw [collision,collision,source_first _ _ j (i+1),source_first _ _ j i,propagate_first A g m n _ j,
      propagate_zero,show n+(i+1)=n+1+i by omega,show l+1-(i+1)=l-i by omega]

variable {a b : ℝ} (Q : Change F k j b) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y a)

lemma pair_successor (l : ℕ) (u : A.RealV) (v : RealAt A y) :
    let p := nextSource P.L (scalingDimension ε) j
    (pairRead A g m k (l+1) j u.val.val v.val.val).re =
      (pairRead A g m (k+1) l p (F.freeR k u + Q.map u).val.val
        (other F.critical E rfl v).val.val).re +
      result A g m (k+1) l p (joinReal F.critical M u v) := by
  intro p
  simp only [pairRead,Complex.add_re,Q.formula,other_formula,result,join_formula,p]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
