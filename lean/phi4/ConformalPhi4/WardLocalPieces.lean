import ConformalPhi4.WardLocalCharges
import ConformalPhi4.WardPointReach

/-! All six local charges followed through the remaining integrations,
including a collision at the last step. -/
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
  {z z' : A.RealV} (hz : A.realEven z = z) (hz' : Anchored.size z.val ≤ unitCap P)
  (hz'' : Spare z'.val a) (u : A.RealV) (hd : |d| ≤ 2*scalarPrice P * Anchored.size u.val)
  (ht' : mass j ≤ T*(Abstract.shell P.L (scalingDimension ε))^i)
open BoxStep

lemma next_mass (A : D.Dynamics P ε) (ht' : mass j ≤ T*(Abstract.shell P.L (scalingDimension ε))^i) :
    mass (nextSource P.L (scalingDimension ε) j) ≤ T*σ^(i+1) := by
  rw [scale_mass (zero_lt_one.trans P.L1),pow_succ,mul_comm ((P.L:ℝ)^(-scalingDimension ε)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht' (shell_bounds A).1.le

include F I cuts h room hu hs hT hK hC hstep hj ht hy hg hg' hv h₀ h₁ h₂ ho hJ hz hz' hz'' hd ht' in
theorem local_pieces (c : ℝ) (l : ℕ) (x : R3)
    (hfee : contactPrice U C J a T * (2:ℝ)^(-δ/2) ≤ K*Abstract.reach P.L ‖x‖ i) :
    let V := F.residualStep Q c d z z' u
    let j' := nextSource P.L (scalingDimension ε) j
    ∃ t₀ t₁ t₂ : A.RealV,
      t₀.val.val = contact A g m k {Δ₀} v.val.val ∧
      t₁.val.val = contact A g m (k+1) {Δ₀} (E.free v.val).val ∧
      t₂.val.val = contact A g m (k+1) {parentMark P.L y} V.val.val ∧
      Abstract.Pieces K σ ρ₀ i l odd (K*r*Abstract.reach P.L ‖x‖ i) d c
        (Anchored.size u.val) (Anchored.size (A.realEven u).val)
        (result A g m (k+1) (l-(i+1)) j' (F.correction Q M Z c d α z u v t₀ t₁ t₂)) := by
  intro V j'
  obtain ⟨t₀,t₁,t₂,he₀,he₁,he₂,hq⟩ := F.local_charges hu hT hC hstep hj ht Q hy hg hg' E M Z
    hv h₀ h₁ h₂ ho hJ hz hz' hz'' u hd ht' c
  have hn := (apply_nonneg _ _).trans h₀
  have hw := (mul_le_mul_of_nonneg_right hfee hn).trans_eq
    (mul_right_comm K (Abstract.reach P.L ‖x‖ i) r)
  have hq' := hq.mono (pow_nonneg (shell_bounds A).1.le _) (apply_nonneg _ _) (apply_nonneg _ _) hw
  exact ⟨t₀,t₁,t₂,he₀,he₁,he₂,Charges.pieces F I cuts h room hu hs hT hK
    (nextSource_BC (zero_lt_one.trans P.L1) _ hj) (next_mass A ht') (k+1) l hq'⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
