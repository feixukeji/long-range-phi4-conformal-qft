import ConformalPhi4.WardPairUpdate
import ConformalPhi4.WardProjectedSequence

/-! The local cost of the change in the normalized numerator, given
the requisite unit identities on the remaining integration. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 5000000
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
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
variable (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (Q : Change F k j (sourceBound U.src T))
variable {δ c α r J : ℝ} (hy : y.lev = 0)
  (hg : δ = 0 ∨ BlockGap {Δ₀} {y} δ)
  (hg' : δ = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) δ)
  (E : Operators A g m C B k y)
  (M : MergeMap A g m k j Δ₀ y (U.cost T * (2:ℝ)^(-δ/2)))
  {a₀ : ℝ} (Z : MergeMap A g m k 0 Δ₀ y a₀)
  {v : RealAt A y} (hv : Parity A (PairPlan.sign odd) v.val.val)
  (h₀ : Anchored.size v.val ≤ r) (h₁ : Spare v.val (J*r))
  (h₂ : |α| ≤ J*r) (ho : odd → α = 0) (hJ : 0 ≤ J)
  (u : A.RealV)
  (ht' : mass j ≤ T*(Abstract.shell P.L (scalingDimension ε))^i)
  {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hε : EndPoint.Small P ε) (hl : Limits A g m)
  (hc : SmallScalar P B ε) (hsp : D.BulkSpare P 10 ε)
open BoxStep

include M Z F I cuts h room hu hs hT hK hC hstep hj ht hy hg hg' hv h₀ h₁ h₂ ho hJ ht' ops hε hl hc hsp in
theorem actual_change (c : ℝ) (m' : ℕ) (x : R3)
    (hfee : contactPrice U C J (Spare.unitPrice P) T * (2:ℝ)^(-δ/2) ≤
      K*Abstract.reach P.L ‖x‖ i)
    (v' : RealAt A (parentMark P.L y)) (w' : A.RealV)
    (hd : d = F.scalarR k u)
    (hw : w' = F.residualStep Q c d (F.unitR k) (F.unitR (k+1)) u)
    (hswap : F.Swap E (m'-(i+1)) (nextSource P.L (scalingDimension ε) j) v)
    (hsplit : F.Split E (m'-(i+1)) (nextSource P.L (scalingDimension ε) j) v α v' w') :
    Abstract.Pieces K σ ρ₀ i m' odd (K*r*Abstract.reach P.L ‖x‖ i) d c
      (Anchored.size u.val) (Anchored.size (A.realEven u).val)
      (F.changeValue k (m'-(i+1)) j c d α u w' v v') := by
  have hbound : |d| ≤ 2*scalarPrice P * Anchored.size u.val := by
    rw [hd]
    exact (F.scalar_bounds hc k u).2.1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (scalarPrice_pos P).le one_le_two) (apply_nonneg _ _))
  have hz : Anchored.size (F.unitR k).val ≤ unitCap P := by
    unfold unitCap; linarith only [F.small_unit k,block_pos P]
  obtain ⟨t₀,t₁,t₂,he₀,he₁,he₂,hq⟩ := F.local_pieces I cuts h room hu hs hT hK hC hstep hj ht Q
    hy hg hg' E M Z hv h₀ h₁ h₂ ho hJ (F.unitR_even k) hz (F.unit_spare hsp (k+1))
    u hbound ht' c m' x hfee
  have he₂' : t₂.val.val = contact A g m (k+1) {parentMark P.L y} w'.val.val :=
    he₂.trans (congrArg (fun v : A.RealV => contact A g m (k+1) {parentMark P.L y} v.val.val) hw.symm)
  have hh := F.pair_update I hu hs hT ops hj ht hε hl Q E M Z (m'-(i+1)) t₀ t₁ t₂
    he₀ he₁ he₂' hw hswap hsplit
  exact hh.symm ▸ hq

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
