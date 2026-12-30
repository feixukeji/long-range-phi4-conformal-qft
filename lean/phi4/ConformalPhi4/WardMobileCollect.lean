import ConformalPhi4.WardMobileSpare
import ConformalPhi4.WardMobileFill

/-! Local charges for changing the source on the filled point, and
for collecting the new residual against the point unit. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hy : y.lev = 0)
    (W : MobileStep A g m C B k y X j (sourceBound U.src T))
    (hT : 0 ≤ T) {s δ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : mass j ≤ T*s)
open Anchored
open PairPlan (component)
variable (hX : IsPoly P.L 0 X) (h₈ : X.card ≤ 8) (hg : δ = 0 ∨ BlockGap X {Δ₀} δ)
  (hg' : δ = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} δ)
  {v : A.RealV} (hv : Parity A (PairPlan.sign odd) v.val.val)
  {a : ℝ} (hb : Spare v.val a)
  (Q : Change F k j (sourceBound U.src T))

include G hX h₈ hg hv hb hs ht in
lemma source_collect (w : A.V y) (c d : ℝ) :
    let b := Anchored.size w
    let e := Anchored.size (Anchored.even w)
    ∃ z : A.RealV, z.val.val = contact A g m k X v.val.val ∧
      Charges odd s (changePrice U T * (fillCap P * (2:ℝ)^(-δ/2) * a))
        d c b e (c • Q.map z) := by
  intro b e
  obtain ⟨z,hz,hb',_⟩ := collect_spare F.critical rfl hX F.small F.units hg v hb hb.even
    (mem_union_right _ (mem_singleton_self Δ₀)) k
  have hp : Parity A (PairPlan.sign odd) z.val.val := by
    rw [hz]; exact contact_parity F.critical k hv
  refine ⟨z,hz,Q.charges F hs ht (apply_nonneg _ _) (apply_nonneg _ _) hp ?_⟩
  exact hb'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (fill_le P h₈) (by positivity)) hb.1)

include G hy hg' hT hs hs₁ ht in
theorem MobileStep.collect (w : RealAt A y) (c d : ℝ) :
    let R := MobileStep.moveCost P C (sourceBound U.src T) T
    let L := fillPrice P {Δ₀} * (2:ℝ)^(-δ/2)
    let b := Anchored.size w.val
    let e := Anchored.size (Anchored.even w.val)
    ∃ z : A.RealV, z.val.val = contact A g m (k+1) {Δ₀} (W.update c w.val).val ∧
      Charges false s (L*R) d c b e z := by
  intro R L b e
  obtain ⟨h₁,h₂⟩ := W.output_spare G hy hT hs hs₁ ht c w
  obtain ⟨z,hz,hb',he'⟩ := collect_spare F.critical (y := parentMark P.L y) rfl
    (Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)) F.small F.units (reverse_gap hg')
    (W.output F c w) h₁ h₂ (mem_union_left _ (mem_singleton_self Δ₀)) (k+1)
  have hL : 0 ≤ L := mul_nonneg (fill_pos _ _).le (by positivity)
  have hR : 0 ≤ R := (MobileStep.moveCost_pos P G.cp _ _).le
  refine ⟨z,hz,⟨?_,?_⟩⟩
  · change Anchored.size (Anchored.even z.val) ≤ _
    refine he'.trans ?_
    change L*(R*(e+s*b+s^2*|c|)) ≤ _
    linarith only [show 0 ≤ L*R*|d| by positivity]
  exact ((PairPlan.component_size true z.val).trans hb').trans_eq (by
    change L*(R*(b+s*|c|)) = _; ring)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
