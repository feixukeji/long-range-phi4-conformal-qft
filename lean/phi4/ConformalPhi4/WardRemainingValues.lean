import ConformalPhi4.WardSeriesLinear
import ConformalPhi4.WardLocalPieces
import ConformalPhi4.WardPairAlgebra

/-! Values with a prescribed number of integrations still to come.
The single insertion is represented by collecting the unit of the
source on the complement of the second hole. -/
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
variable {a a₀ : ℝ} (Q : Change F k j (sourceBound U.src T)) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y a) (Z : MergeMap A g m k 0 Δ₀ y a₀)

def pairValue (g m : ℝ) (k l : ℕ) (j : E3 → ℝ) (u : A.RealV) (v : RealAt A y) :=
  (pairRead A g m k l j u.val.val v.val.val).re

def finalValue (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ) (v : Data A) :=
  (terminal A g m (k+l) (propagate A g m k j v l)).re

def singleValue (k l : ℕ) (j : E3 → ℝ) (v : RealAt A y) :=
  pairValue g m k l j (F.unitR k) v +
    finalValue A g m k l j (contact A g m k {Δ₀} v.val.val)

lemma single_step (l : ℕ) (v : RealAt A y) (t : A.RealV)
    (ht : t.val.val = contact A g m k {Δ₀} v.val.val) :
    let p := nextSource P.L (scalingDimension ε) j
    F.singleValue k (l+1) j v =
      pairValue g m (k+1) l p (F.freeR k (F.unitR k) + Q.map (F.unitR k))
        (other F.critical E rfl v) + result A g m (k+1) l p (joinReal F.critical M (F.unitR k) v) +
      result A g m (k+1) l p (F.freeR k t + Q.map t) := by
  intro p
  have h₁ : pairValue g m k (l+1) j (F.unitR k) v = _ := F.pair_successor Q E M l (F.unitR k) v
  have h₂ : finalValue A g m k (l+1) j (contact A g m k {Δ₀} v.val.val) =
      result A g m k (l+1) j t := by rw [← ht]; rfl
  exact congrArg₂ (· + ·) h₁ (h₂.trans (F.result_step Q l t))

include F I hu hs hT hj ht in
theorem denominator_step (l : ℕ) (w : A.RealV) (c d : ℝ)
    (he : let p := nextSource P.L (scalingDimension ε) j
          result A g m (k+1) l p (F.freeR k (F.unitR k)) =
            result A g m (k+1) l p (F.unitR (k+1))) :
    let p := nextSource P.L (scalingDimension ε) j
    let w' := F.residualStep Q c d (F.unitR k) (F.unitR (k+1)) w
    c * result A g m k (l+1) j (F.unitR k) + result A g m k (l+1) j w =
      (c+d) * result A g m (k+1) l p (F.unitR (k+1)) + result A g m (k+1) l p w' := by
  intro p w'
  obtain ⟨R,hR⟩ := F.remaining I hu hs hT
    (nextSource_BC (zero_lt_one.trans P.L1) _ hj) (next_bound A ht) (k+1) l
  have he' : R (F.freeR k (F.unitR k)) = R (F.unitR (k+1)) :=
    (hR _).trans (he.trans (hR _).symm)
  have hh := Abstract.project_denominator (X := A.RealV) (F.freeR k) Q.map R
    (F.unitR k) (F.unitR (k+1)) w w' c d rfl he'
  simp only [hR] at hh
  exact (congrArg₂ (· + ·) (congrArg (c * ·) (F.result_step Q l (F.unitR k)))
    (F.result_step Q l w)).trans hh

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
