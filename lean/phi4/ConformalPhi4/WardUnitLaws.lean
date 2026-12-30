import ConformalPhi4.WardEndCollect
import ConformalPhi4.WardActualChange

/-! The zero-field identities and the corresponding statements
with a remaining source. The latter are tested on the actual series
as opposed to a quotient by the kernel of one terminal functional. -/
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
variable {δ a₀ : ℝ} (Q : Change F k j (sourceBound U.src T)) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y (U.cost T * (2:ℝ)^(-δ/2))) (Z : MergeMap A g m k 0 Δ₀ y a₀)
variable {c d α : ℝ} {w w' : A.RealV} {v : RealAt A y} {v' : RealAt A (parentMark P.L y)}

structure UnitLaws (F : Frame A g m C B) : Prop where
  preserve : ∀ k l j, Located {Δ₀} j →
    result A g m (k+1) l j (F.freeR k (F.unitR k)) =
    result A g m (k+1) l j (F.unitR (k+1))
  collect : ∀ k l j, Located {Δ₀} j → ∀ y : Blk, y.lev = 0 → ∀ Y : RealAt A y,
    Y.val.val = unitMark A g m k {y} → ∀ w : A.RealV, Collects g m k l j Y w
  swap : ∀ k l j, Located {Δ₀} j → ∀ y : Blk, y.lev = 0 → ∀ E : Operators A g m C B k y,
    ∀ v : RealAt A y, F.Swap E l j v
  touch : ∀ k l j, Located {Δ₀} j → ∀ y : Blk, y.lev = 0 → Tch P.L Δ₀ y →
    ∀ (w : A.RealV) (v : RealAt A y), pairValue g m k l j w v = 0

lemma located_center (P : Plan N) {j : E3 → ℝ} (hj : Located {Δ₀} j) (d : ℝ) :
    Located {Δ₀} (nextSource P.L d j) := by
  have h := located_next hj P.odd d
  have he : nextRegion P.L {Δ₀} = {Δ₀} := by
    rw [nextRegion,cover,image_singleton,image_singleton]; exact congrArg singleton (parent_origin P)
  rwa [he] at h

include F I hu hs hT in
theorem UnitLaws.den (laws : F.UnitLaws) (hj' : Located {Δ₀} j) (ht' : mass j ≤ T) (l : ℕ)
    (hw : w' = F.residualStep Q c d (F.unitR k) (F.unitR (k+1)) w) :
    let p := nextSource P.L (scalingDimension ε) j
    c * result A g m k (l+1) j (F.unitR k) + result A g m k (l+1) j w =
      (c+d) * result A g m (k+1) l p (F.unitR (k+1)) + result A g m (k+1) l p w' := by
  subst w'
  exact F.denominator_step I hu hs hT hj'.1 ht' Q l w c d
    (laws.preserve k l _ (located_center P hj' _))

include F I hu hs hT ops hε hl in
theorem UnitLaws.split (laws : F.UnitLaws) (hj' : Located {Δ₀} j) (ht' : mass j ≤ T)
    (hsp : D.BulkSpare P 10 ε) (l : ℕ) {s : ℝ} (hv : Spare v'.val s)
    (he : (E.free v.val).val = v'.val.val + α • unitMark A g m (k+1) {parentMark P.L y}) :
    F.Split E l j v α v' w' := by
  obtain ⟨Y,hY,hY',_⟩ := other_unit F.critical (y := parentMark P.L y) rfl F.small F.units hsp (k+1)
  have he' : other F.critical E rfl v = v' + α • Y := by
    apply Subtype.ext
    apply Subtype.ext
    change (E.free v.val).val = v'.val.val + α • Y.val.val
    rw [hY,he]
  exact F.split_unit I hu hs hT ops hj'.1 ht' hε hl E l Y hY hv hY' he'
    (laws.collect _ _ _ hj' _ rfl _ hY _) (laws.collect _ _ _ hj' _ rfl _ hY _)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
