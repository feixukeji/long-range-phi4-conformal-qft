import ConformalPhi4.WardUnitLaws

/-! With the unit identities verified, the complete local estimate
only needs the actual free representative, its scalar and the spare
power at the input. -/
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
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
variable (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hj : Located {Δ₀} j)
  (Q : Change F k j (sourceBound U.src T))
variable {δ c α r J : ℝ} (hy : y.lev = 0)
  (hg : δ = 0 ∨ BlockGap {Δ₀} {y} δ)
  (hg' : δ = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) δ)
  (E : Operators A g m C B k y)
  {v : RealAt A y} (hv : Parity A (PairPlan.sign odd) v.val.val)
  (h₀ : Anchored.size v.val ≤ r) (h₁ : Spare v.val (J*r))
  (h₂ : |α| ≤ J*r) (ho : odd → α = 0) (hJ : 0 ≤ J)
  (u : A.RealV)
  (ht' : mass j ≤ T*(Abstract.shell P.L (scalingDimension ε))^i)
  {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hε : EndPoint.Small P ε) (hl : Limits A g m)
  (hc : SmallScalar P B ε) (hsp : D.BulkSpare P 10 ε)
  (laws : F.UnitLaws)
open BoxStep

include F I cuts h room hu hs hT hK hC hstep hj hy hg hg' hv h₀ h₁ h₂ ho hJ ht' ops hε hl hc hsp laws in
theorem law_change (c : ℝ) (m' : ℕ) (x : R3)
    (hfee : contactPrice U C J (Spare.unitPrice P) T * (2:ℝ)^(-δ/2) ≤
      K*Abstract.reach P.L ‖x‖ i)
    (v' : RealAt A (parentMark P.L y)) (w' : A.RealV)
    (hd : d = F.scalarR k u)
    (hw : w' = F.residualStep Q c d (F.unitR k) (F.unitR (k+1)) u)
    {t : ℝ} (hv' : Spare v'.val t)
    (he : (E.free v.val).val = v'.val.val + α • unitMark A g m (k+1) {parentMark P.L y}) :
    Abstract.Pieces K σ ρ₀ i m' odd (K*r*Abstract.reach P.L ‖x‖ i) d c
      (Anchored.size u.val) (Anchored.size (A.realEven u).val)
      (F.changeValue k (m'-(i+1)) j c d α u w' v v') := by
  have ht := ht'.trans (mul_le_of_le_one_right hT
    (pow_le_one₀ (shell_bounds A).1.le (shell_bounds A).2.le))
  obtain ⟨M⟩ := hu.operator F.critical rfl hy hj.1 ht hg' k
  have h0 : mass 0 ≤ T := by simpa [mass] using hT
  obtain ⟨Z⟩ := hu.operator F.critical (x := Δ₀) rfl hy (located_zero {Δ₀}).1 h0 hg' k
  have hj' := located_center P hj (scalingDimension ε)
  exact F.actual_change I cuts h room hu hs hT hK hC hstep hj.1 ht Q hy hg hg' E M Z
    hv h₀ h₁ h₂ ho hJ u ht' ops hε hl hc hsp c m' x hfee v' w' hd hw
    (laws.swap k _ _ hj' y hy E v)
    (UnitLaws.split F I hu hs hT ops hε hl E laws hj' (next_bound A ht) hsp _ hv' he)

lemma centered_gap {x : R3} {r : ℕ} {Y : Blk} (hx : x.ofLp ∈ cube Y.pos) (hi : r ≤ i) :
    let y := anchorAt P.L Y i
    let δ := clearance P.L r x (i+1)
    (δ = 0 ∨ BlockGap {Δ₀} {y} δ) ∧
    (δ = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) δ) := by
  intro y δ
  have hL : 3 ≤ P.L := by have := P.L180; omega
  have hg := region_gap P.odd hL hx r i
  have hg' := cover_gap P.odd hL hx r i
  rw [centered P hi] at hg hg'
  have hv : δ ≤ clearance P.L r x i := by
    unfold δ clearance
    have h := P.L1
    have h₁ := div_le_div_of_nonneg_left (norm_nonneg x)
      (pow_pos (zero_lt_one.trans h) i) (pow_le_pow_right₀ h.le (Nat.le_succ i))
    change ‖x‖ / (P.L:ℝ)^(i+1) ≤ ‖x‖ / (P.L:ℝ)^i at h₁
    exact max_le_max le_rfl (by linarith only [h₁])
  refine ⟨?_,hg'⟩
  rcases hg with h|h
  · exact Or.inl (le_antisymm (hv.trans_eq h) (le_max_left _ _))
  right
  intro a ha b hb
  obtain ⟨q,hq⟩ := h a ha b hb
  exact ⟨q,(add_le_add hv le_rfl).trans hq⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
