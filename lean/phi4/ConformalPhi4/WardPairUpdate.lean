import ConformalPhi4.WardEndSingle

/-! Exact change of a connected numerator after splitting off both
scalar coordinates. Unit collection under subsequent integration is
stated separately from the estimates. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 5200000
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
variable {δ a₀ : ℝ} (Q : Change F k j (sourceBound U.src T)) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y (U.cost T * (2:ℝ)^(-δ/2))) (Z : MergeMap A g m k 0 Δ₀ y a₀)
variable {c d α : ℝ} {w w' : A.RealV} {v : RealAt A y} {v' : RealAt A (parentMark P.L y)}

def Swap (F : Frame A g m C B) (E : Operators A g m C B k y)
    (l : ℕ) (p : E3 → ℝ) (v : RealAt A y) :=
  let V := other F.critical E rfl v
  pairValue g m (k+1) l p (F.freeR k (F.unitR k)) V +
    (finalValue A g m (k+1) l p
        (toFineLayer P.L (merge A g m k 0 (F.unitR k).val.val v.val.val)) +
      finalValue A g m (k+1) l p (toFineLayer P.L (oneMark A g m k 0
        (contact A g m k {Δ₀} v.val.val)))) =
    F.singleValue (k+1) l p V

def Split (F : Frame A g m C B) (E : Operators A g m C B k y)
    (l : ℕ) (p : E3 → ℝ) (v : RealAt A y) (α : ℝ) (v' : RealAt A (parentMark P.L y))
    (w' : A.RealV) :=
  let V := other F.critical E rfl v
  F.singleValue (k+1) l p V =
      F.singleValue (k+1) l p v' + α * result A g m (k+1) l p (F.unitR (k+1)) ∧
    pairValue g m (k+1) l p w' V +
      α * finalValue A g m (k+1) l p (contact A g m (k+1) {parentMark P.L y} w'.val.val) =
    pairValue g m (k+1) l p w' v' + α * result A g m (k+1) l p w'

def changeValue (F : Frame A g m C B) (k l : ℕ) (j : E3 → ℝ) (c d α : ℝ)
    (w w' : A.RealV) (v : RealAt A y) (v' : RealAt A (parentMark P.L y)) :=
  let p := nextSource P.L (scalingDimension ε) j
  c * F.singleValue k (l+1) j v + pairValue g m k (l+1) j w v -
    ((c+d)*F.singleValue (k+1) l p v' + pairValue g m (k+1) l p w' v' +
      α*((c+d)*result A g m (k+1) l p (F.unitR (k+1)) + result A g m (k+1) l p w'))

include F I hu hs hT ops hj ht hε hl in
theorem pair_update (l : ℕ) (t₀ t₁ t₂ : A.RealV)
    (ht₀ : t₀.val.val = contact A g m k {Δ₀} v.val.val)
    (ht₁ : t₁.val.val = contact A g m (k+1) {Δ₀} (E.free v.val).val)
    (ht₂ : t₂.val.val = contact A g m (k+1) {parentMark P.L y} w'.val.val)
    (hw : w' = F.residualStep Q c d (F.unitR k) (F.unitR (k+1)) w)
    (h₀ : F.Swap E l (nextSource P.L (scalingDimension ε) j) v)
    (h₁ : F.Split E l (nextSource P.L (scalingDimension ε) j) v α v' w') :
    F.changeValue k l j c d α w w' v v' = result A g m (k+1) l
      (nextSource P.L (scalingDimension ε) j) (F.correction Q M Z c d α (F.unitR k) w v t₀ t₁ t₂) := by
  let p := nextSource P.L (scalingDimension ε) j
  let V := other F.critical E rfl v
  have hj' := nextSource_BC (zero_lt_one.trans P.L1) (scalingDimension ε) hj
  have ht' := next_bound A ht
  obtain ⟨R,hR⟩ := F.remaining I hu hs hT hj' ht' (k+1) l
  obtain ⟨N',hN⟩ := F.pair_linear I hu hs hT ops hj' ht' hε hl
    (y := parentMark P.L y) rfl (k+1) l
  have hV : V.val.val = (E.free v.val).val := move_val (A := A) rfl (E.free v.val)
  have hT₁ : F.singleValue (k+1) l p V = N' (F.unitR (k+1)) V + R t₁ := by
    simp only [singleValue,pairValue,hN,hR,result,finalValue,ht₁,hV,p]
  have hM : R (joinReal F.critical Z (F.unitR k) v + F.freeR k t₀) =
      finalValue A g m (k+1) l p
        (toFineLayer P.L (merge A g m k 0 (F.unitR k).val.val v.val.val)) +
      finalValue A g m (k+1) l p (toFineLayer P.L (oneMark A g m k 0
        (contact A g m k {Δ₀} v.val.val))) := by
    rw [map_add]
    simp only [hR,result,finalValue,join_formula,F.free_formula,ht₀,p]
  have hZ : R t₂ = finalValue A g m (k+1) l p
      (contact A g m (k+1) {parentMark P.L y} w'.val.val) := by
    rw [hR,result,ht₂]; rfl
  have h₀' := (congrArg₂ (· + ·) (hN (F.freeR k (F.unitR k)) V) hM).trans
    (Eq.trans h₀ hT₁)
  have h₁' := (hT₁.symm.trans h₁.1).trans (congrArg (fun x =>
    F.singleValue (k+1) l p v' + α*x) (hR (F.unitR (k+1))).symm)
  have h₂' := (congrArg₂ (· + ·) (hN w' V) (congrArg (α * ·) hZ)).trans
    (h₁.2.trans (congrArg₂ (· + ·) (hN w' v').symm (congrArg (α * ·) (hR w').symm)))
  have hh := Abstract.project_pair (X := A.RealV) (Y := RealAt A y)
    (Z := RealAt A (parentMark P.L y)) (F.freeR k) Q.map N' (joinReal F.critical M)
    (joinReal F.critical Z) R (F.unitR k) (F.unitR (k+1)) w w' v V v' t₀ t₁ t₂ c d α
    (F.singleValue (k+1) l p v') hw h₀' h₁' h₂'
  simp only [hN,hR] at hh
  have hS := F.single_step Q E M l v t₀ ht₀
  have hP : pairValue g m k (l+1) j w v = _ := F.pair_successor Q E M l w v
  unfold changeValue
  rw [hS,hP]
  exact hh

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
