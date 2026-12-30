import ConformalPhi4.WardPrefixFree
import ConformalPhi4.WardEarlyMerge

/-! Before the first projection the separated source has no scalar
coordinate. Only the second scalar produces a hole correction. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4800000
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
variable {B₀ : Finset Blk} {w : Family A} {a b d : ℝ}
    (hw : Volume.Input A (2*P.κ) B₀ w)
    (hr : RealData (values w)) (ha : 0 ≤ a)
    (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
    (hp : Located B₀ j)
    (laws : PrefixLaws A g m)
variable (E : Operators A g m C B k y) {α J : ℝ}
  {v : RealAt A y} {v' : RealAt A (parentMark P.L y)}
  (he : (E.free v.val).val = v'.val.val + α • unitMark A g m (k+1) {parentMark P.L y})

def earlyDelta (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ)
    (w : Data A) (v : RealAt A y) (v' : RealAt A (parentMark P.L y)) (α : ℝ) :=
  let p := nextSource P.L (scalingDimension ε) j
  let W := advance A g m k j w
  (pairRead A g m k (l+1) j w v.val.val).re -
    ((pairRead A g m (k+1) l p W v'.val.val).re + α * finalValue A g m (k+1) l p W)

private lemma read_sub {X : Type} [AddCommGroup X] [Module ℝ X]
    (R : X →ₗ[ℝ] ℝ) (u v : X) (a : ℝ) : R (u-a • v) = R u - a * R v := by
  rw [map_sub,map_smul,smul_eq_mul]

include F I hu hs hT ops ht hε hl hw hp laws he in
theorem prefix_delta (hsp : D.BulkSpare P 10 ε) (l : ℕ) (W m₀ t : A.RealV)
    (hW : W.val.val = advance A g m k j (values w))
    (hmark : AtMark A 0 (nextRegion P.L B₀) W.val.val)
    (hm : m₀.val.val = merged A g m k j (values w) v.val.val)
    (ht₀ : t.val.val = contact A g m (k+1) {parentMark P.L y} W.val.val) :
    earlyDelta A g m k l j (values w) v v' α =
      result A g m (k+1) l (nextSource P.L (scalingDimension ε) j) (m₀ - α • t) := by
  let p := nextSource P.L (scalingDimension ε) j
  let Y := parentMark P.L y
  have hY : Y.lev = 0 := rfl
  have hj' := located_next hp P.odd (scalingDimension ε)
  have ht' := next_bound A ht
  have hB : IsPoly P.L 0 (nextRegion P.L B₀) :=
    isPoly_blockAtLayer P.odd.pos (cover_poly P.odd hw.1)
  obtain ⟨K,hK,hK'⟩ := input_of_mark hB hmark
  have hc := laws.collect (k+1) l _ p hj' K hK' Y hY
  rw [hK,← ht₀] at hc
  obtain ⟨U',hU',_⟩ := other_unit F.critical hY F.small F.units
    hsp (k+1)
  have he' : other F.critical E rfl v = v' + α • U' := by
    apply Subtype.ext; apply Subtype.ext
    change (E.free v.val).val = v'.val.val + α • U'.val.val
    rw [hU',he]
  have hc' : pairValue g m (k+1) l p W U' + result A g m (k+1) l p t =
      result A g m (k+1) l p W := by
    rw [pairValue,hU']; exact hc
  have hp' := F.pair_split I hu hs hT ops hj'.1 ht' hε hl hY (k+1) l W v' U' α
  have h₁ : (pairRead A g m k (l+1) j (values w) v.val.val).re =
      pairValue g m (k+1) l p W (v' + α • U') + result A g m (k+1) l p m₀ := by
    rw [pairRead,Complex.add_re,← he',pairValue,result,other_formula,hW,hm]; rfl
  obtain ⟨R,hR⟩ := F.remaining I hu hs hT hj'.1 ht' (k+1) l
  have hR' : result A g m (k+1) l p (m₀ - α • t) =
      result A g m (k+1) l p m₀ - α * result A g m (k+1) l p t := by
    simpa only [hR] using read_sub (X := A.RealV) R m₀ t α
  have h₂ : earlyDelta A g m k l j (values w) v v' α =
      (pairRead A g m k (l+1) j (values w) v.val.val).re -
        (pairValue g m (k+1) l p W v' + α * result A g m (k+1) l p W) := by
    simp only [earlyDelta,pairValue,result,finalValue,hW,p]
  rw [h₂,h₁,hp',← hc']
  apply Eq.trans _ hR'.symm; ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
