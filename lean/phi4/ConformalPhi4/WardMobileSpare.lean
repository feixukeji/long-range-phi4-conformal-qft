import ConformalPhi4.WardMobileSequence

/-! Spare weight after all scalar subtractions. The estimate on the
even part is independent of the odd part of the unperturbed input. -/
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

lemma sub_family {ι : Type} {a b : ℝ} {v : A.V y} (hv : Spare v a)
    (S : Finset ι) (u : ι → A.V y) (d : ι → ℝ)
    (hu : ∀ Y ∈ S, Spare (u Y) b) :
    Spare (v - ∑ Y ∈ S, d Y • u Y) (a + (∑ Y ∈ S, |d Y|)*b) := by
  induction S using Finset.induction_on with
  | empty => simpa using hv
  | @insert Y S hn ih =>
    rw [sum_insert hn,sum_insert hn,add_mul,add_comm (|d Y| * b),← add_assoc,
      add_comm (d Y • u Y),← sub_sub]
    exact (ih (fun Z hz => hu Z (mem_insert_of_mem hz))).sub
      ((hu Y (mem_insert_self _ _)).smul _)

def remCap (P : Plan N) (C : ℝ) := 2*C + movingPrice P * mobileCap P

namespace MobileStep
include G hy in
lemma rem_spare (v : A.V y) :
    Spare (W.Z.remainder W.E v) (remCap P C * Anchored.size v) := by
  have hu (Y : Finset Blk) (hY : Y ∈ Flow.sm P.L y) : Spare (W.Z.unit Y) (mobileCap P) := by
    have h := small_legal (P := P) hy hY
    exact F.mobile_spare (next_poly h.1) G.spare ((next_card _ _).trans h.2.1) _
      (W.Z.exact_unit Y hY)
  have h₁ := sub_family (Spare.free F.critical F.small G.cp G.step W.E v)
    _ _ (A.movingCoeff g m k false v) hu
  have he : Anchored.size (Anchored.even v) ≤ Anchored.size v := PairPlan.component_size false _
  have hb := (CoverUnits.total_scalar F.critical F.small hy v k).trans
    (mul_le_mul_of_nonneg_left he (movingPrice_pos P).le)
  refine h₁.mono ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (mobile_one P)))).trans_eq ?_)
  unfold remCap; ring

def output (F : Frame A g m C B) (W : MobileStep A g m C B k y X j (sourceBound U.src T))
    (c : ℝ) (w : RealAt A y) : RealAt A (parentMark P.L y) :=
  ⟨W.update c w.val,W.real F c w⟩

def moveCost (P : Plan N) (C a T : ℝ) := remCap P C + mobilePrice P a T

lemma moveCost_pos (P : Plan N) (hC : 0 < C) (a T : ℝ) : 0 < moveCost P C a T := by
  have hp := movingPrice_pos P
  have hn := zero_le_one.trans (mobile_one P)
  have ha : 0 < mobilePrice P a T := hp.trans_le (le_max_left _ _)
  unfold moveCost remCap
  positivity

include G hy hT hs hs₁ ht in
theorem output_spare (c : ℝ) (w : RealAt A y) :
    let R := moveCost P C (sourceBound U.src T) T
    let b := Anchored.size w.val
    let e := Anchored.size (Anchored.even w.val)
    let z := (W.output F c w).val
    Spare z (R*(b+s*|c|)) ∧ Spare (A := A) (Anchored.even z) (R*(e+s*b+s^2*|c|)) := by
  intro R b e z
  let H := mobilePrice P (sourceBound U.src T) T
  have hH : 0 ≤ H := (movingPrice_pos P).le.trans (le_max_left _ _)
  have hp : 0 ≤ remCap P C := add_nonneg (mul_nonneg zero_le_two G.cp.le)
    (mul_nonneg (movingPrice_pos P).le (zero_le_one.trans (mobile_one P)))
  have hb : 0 ≤ b := apply_nonneg _ _
  have he : 0 ≤ e := apply_nonneg _ _
  obtain ⟨h₁,h₂⟩ := W.Q.inject (sourceBound_pos _ _).le hT hs ht
    (le_rfl : H ≤ H) W.even_unit W.budget.size_le c w.val
  have hz : z = W.Z.remainder W.E w.val + W.Q.map (c • W.u.val + w.val) := rfl
  rw [hz,map_add Anchored.even,← W.Z.even_rem F.critical W.E]
  constructor
  · refine ((W.rem_spare G hy w.val).add h₁).mono ?_
    change remCap P C * b + H*s*(|c|+b) ≤ (remCap P C + H)*(b+s*|c|)
    linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb hs₁) hH,
      show 0 ≤ remCap P C * (s*|c|) by positivity]
  refine ((W.rem_spare G hy (Anchored.even w.val)).add h₂).mono ?_
  change remCap P C * e + H*(s*b+s^2*|c|) ≤ (remCap P C + H)*(e+s*b+s^2*|c|)
  linarith only [show 0 ≤ H*e by positivity,show 0 ≤ remCap P C*(s*b+s^2*|c|) by positivity]

end MobileStep
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
