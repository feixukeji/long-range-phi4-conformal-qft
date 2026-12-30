import ConformalPhi4.WardMobileCharges

/-! Six charges with the actual remaining integrations. The right
side is written entirely in terms of canonical activity data. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 5400000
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hy : y.lev = 0)
    (W : MobileStep A g m C B k y X j (sourceBound U.src T))
    (hT : 0 ≤ T) {s δ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : mass j ≤ T * (Abstract.shell P.L (scalingDimension ε))^i)
open Anchored
open PairPlan (component)
variable (hX : IsPoly P.L 0 X) (h₈ : X.card ≤ 8) (hg : δ = 0 ∨ BlockGap X {Δ₀} δ)
  (hg' : δ = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} δ)
  {v : A.RealV} (hv : Parity A (PairPlan.sign odd) v.val.val)
  {a : ℝ} (hb : Spare v.val a)
  (Q : Change F k j (sourceBound U.src T))
variable (hj : Ward1.BC j)
  (hd : δ = 0 ∨ BlockGap (cover P.L {y}) (cover P.L {Δ₀}) δ)
  {α : ℝ} (ha : |α| ≤ a) (ho : odd → α = 0)

def shellImage (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : E3 → ℝ) (w : Data A) :=
  toFineLayer P.L (oneMark A g m k j w)

def mobileData (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : E3 → ℝ) (X : Finset Blk)
    (c α : ℝ) (w : A.V y) (w' v : Data A) :=
  let t := contact A g m k X v
  mergedData A g m k j c (unitMark A g m k X) w.val v +
    c • (shellImage A g m k j t - shellImage A g m k 0 t) +
    -collectedSum A g m k w (shellImage A g m k 0 v) +
    -(α • contact A g m (k+1) {Δ₀} w')

lemma Change.read_map (t : A.RealV) :
    (Q.map t).val.val = shellImage A g m k j t.val.val - shellImage A g m k 0 t.val.val := by
  have h := Q.formula t
  change (F.freeR k t).val.val + (Q.map t).val.val = _ at h
  rw [F.free_formula] at h
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h))

include G hy hT ht hX h₈ hg hg' hv hb hj hd ha ho in
theorem MobileStep.pieces (c d : ℝ) (w : RealAt A y) (l : ℕ) (x : R3)
    (hk : runPrice P (sourceBound U.src T) T ≤ K)
    (hfee : mobileFee U C T * (2:ℝ)^(-δ/2) ≤ K*Abstract.reach P.L ‖x‖ i) :
    let j' := nextSource P.L (scalingDimension ε) j
    Abstract.Pieces K σ ρ₀ i l odd (K*a*Abstract.reach P.L ‖x‖ i) d c
      (Anchored.size w.val) (Anchored.size (Anchored.even w.val))
      (finalValue A g m (k+1) (l-(i+1)) j'
        (mobileData A g m k j X c α w.val (W.update c w.val).val v.val.val)) := by
  intro j'
  have hs := pow_nonneg (shell_bounds A).1.le i
  have hs₁ := pow_le_one₀ (shell_bounds A).1.le (shell_bounds A).2.le (n := i)
  have ht' := ht.trans (mul_le_of_le_one_right hT hs₁)
  obtain ⟨Q⟩ := F.change G.ready.source G.small hj ht' k
  obtain ⟨z,t₀,t₁,t₂,hz,he₀,he₁,he₂,hq⟩ :=
    W.charges G hy hT hs hs₁ ht hX h₈ hg hg' hv hb Q hj hd ha ho c d w
  have hm : (mobileCorrection Q c α z t₀ t₁ t₂).val.val =
      mobileData A g m k j X c α w.val (W.update c w.val).val v.val.val := by
    simp only [mobileCorrection,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_neg,
      hz,Q.read_map,he₀,he₁,he₂,W.exact_unit,(F.step k).free_formula F.critical,mobileData,shellImage]
  rw [← hm]
  have hw := (mul_le_mul_of_nonneg_right hfee hb.1).trans_eq
    (mul_right_comm K (Abstract.reach P.L ‖x‖ i) a)
  exact Charges.pieces F G.links.input G.cuts G.links.normalized G.room G.ready G.small hT hk
    (nextSource_BC (zero_lt_one.trans P.L1) _ hj) (next_mass A ht) (k+1) l
    (hq.mono hs (apply_nonneg _ _) (apply_nonneg _ _) hw)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
