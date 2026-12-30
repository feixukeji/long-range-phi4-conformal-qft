import ConformalPhi4.WardMobileExpand
import ConformalPhi4.WardMobileBalance

/-! Exact change of the numerator in one projected source step,
including all scalar contributions at the output. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 5900000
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk} (hy : y.lev = 0)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hj : Located X j) {a : ℝ}
variable (ht : mass j ≤ T) (hT : 0 ≤ T)
  (W : MobileStep A g m C B k y X j (sourceBound U.src T))
  (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
  (v : A.RealV) (hv : Spare v.val a)
variable (H : MobileLaws A g m) (h₈ : X.card ≤ 8)

lemma mobilePair_step (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ)
    (j : E3 → ℝ) (w v : Data A) :
    let p := nextSource P.L (scalingDimension ε) j
    mobilePair A g m k (l+1) j w v =
      mobilePair A g m (k+1) l p (shellImage A g m k j w) (shellImage A g m k 0 v) +
      finalValue A g m (k+1) l p (toFineLayer P.L (merge A g m k j w v)) := rfl

lemma finalValue_step (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ) (w : Data A) :
    finalValue A g m k (l+1) j w =
      finalValue A g m (k+1) l (nextSource P.L (scalingDimension ε) j)
        (shellImage A g m k j w) := by
  rw [finalValue,finalValue,propagate_first,show k+(l+1) = k+1+l by omega]; rfl

lemma mobileSingle_step (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ)
    (X : Finset Blk) (v : Data A) :
    mobileSingle A g m k (l+1) j X v =
      mobilePair A g m k (l+1) j (unitMark A g m k X) v +
      finalValue A g m k (l+1) j (contact A g m k X v) := rfl

include G hX hx hj ht hT hw hv H h₈ in
theorem MobileStep.identity (c α : ℝ) (l : ℕ) {v' : A.RealV} {t : ℝ}
    (hv' : Spare v'.val t) (he : F.freeR k v = v' + α • F.unitR (k+1)) :
    let p := nextSource P.L (scalingDimension ε) j
    let d := W.scalar w.val
    let z := (W.update c w.val).val
    let Y := nextRegion P.L X
    c * mobileSingle A g m k (l+1) j X v.val.val + mobilePair A g m k (l+1) j w.val.val v.val.val -
      ((c+d)*mobileSingle A g m (k+1) l p Y v'.val.val +
        mobilePair A g m (k+1) l p z v'.val.val +
        α*((c+d)*mobileZ A g m (k+1) l p Y + finalValue A g m (k+1) l p z)) =
      finalValue A g m (k+1) l p (mobileData A g m k j X c α w.val z v.val.val) := by
  intro p d z Y
  have hp : Located Y p := located_next hj P.odd _
  have hp' : mass p ≤ T := next_bound A ht
  have hY := next_poly hX
  have h₀ : AtMark A 0 Y (W.output F c w).val.val :=
    W.supported F G.ready.source hj.1 ht hX w.val hw c
  have h₁ := W.balance G hX hx w hw (F.freeR k v) (F.free_spare G.cp G.step k v) H hp hp' c l
  have h₂ := H.swap k l p X hX hp v
  have h₄ := G.mobile_single_split hY (next_mem P.L hx) hp hp' ((next_card _ _).trans h₈)
    α (k+1) l v' hv'
  have h₅ := G.mobile_pair_split hY (next_mem P.L hx) hp hp' (W.output F c w) h₀ α (k+1) l v'
  rw [← he] at h₄ h₅
  have hV : (F.freeR k v).val.val = shellImage A g m k 0 v.val.val := F.free_formula k v
  have hz : (W.output F c w).val.val = z := rfl
  simp only [hV,hz] at h₁ h₄ h₅
  have h₃ := W.expand G (hX.2 _ hx) hX ht hT w v hv hj.1 c α l
  simp only [mobileSingle_step A g m k l,mobilePair_step A g m k l,finalValue_step A g m k l]
  refine Eq.trans ?_ h₃.symm
  exact mobile_account h₁ h₂ (sub_add_cancel _ _) h₄ h₅

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
