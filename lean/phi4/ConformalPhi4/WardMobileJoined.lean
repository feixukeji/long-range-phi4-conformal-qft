import ConformalPhi4.WardMobileShift

/-! Treat the shifted intersection as a centered mark after one
source integration. The depth-zero reading uses the zero-field jet. -/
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
variable {F} (G : Context F U)
    (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    {a : ℝ} (v : A.RealV) (ha : Spare v.val a)

def mobileShiftPrice (D : DCutoff) (U : PairPlan P) (M T : ℝ) (r : ℕ) :=
  max 1 (stepPrice U T) * startPrice D P M r * reachPrice (2*(blocks r).card)

include G hf hr ht ha in
theorem Context.mobile_joined (hT : 0 ≤ T) (hk : runPrice P (sourceBound U.src T) T ≤ K)
    (hL : (P.L:ℝ) ≤ K) (hs : mobileShiftPrice D U M T r ≤ K) (n l : ℕ) :
    let b := K * a * Abstract.reach P.L ‖x‖ 0
    Abstract.Joined K σ ρ₀ 0 l b b
      (finalValue A g m n l (f ∘ euclid) (mobileInitial A g m n r x f v)) := by
  intro b
  let j := f ∘ euclid
  let z := mobileInitial A g m n r x f v
  let d := shiftSize D P M r x a
  let t := max 1 (stepPrice U T)
  have hd : 0 ≤ d := shiftSize_nn D P M r x ha.1
  have h₁ : 1 ≤ t := le_max_left _ _
  have h₂ : stepPrice U T ≤ t := le_max_right _ _
  have ht' : 0 ≤ t := zero_le_one.trans h₁
  have hj := (hf.encloses hr).located hf.bounded.compact
  obtain ⟨hz,w,hw,hb⟩ := G.initial_step hf hr ht v ha n
  obtain ⟨c,u,hc,hu,hq,_,he⟩ := F.source_tail G.links.input G.cuts G.links.normalized G.room
    G.ready G.small hT hk n 1 w hj.1 ht
  have p := budget A ((price_one _ _ _).trans hk)
  let B₁ := fun i => Anchored.size (u i).val
  let E₁ := fun i => Anchored.size (A.realEven (u i)).val
  have hw' : B₁ 0 ≤ t*d := by
    unfold B₁; rw [hu]; exact hb.trans (mul_le_mul_of_nonneg_right h₂ hd)
  have hq' := hq.prefix p (prefix_room A (by rw [pow_one]; exact hL)) hc hw'
  have h₀ : Abstract.prepend 1 0 c 0 = 0 := Abstract.prepend_before _ _ one_pos
  have bound : |finalValue A g m n l j z - Abstract.prepend 1 0 c l| ≤
      Abstract.prepend 1 (t*d) E₁ l := by
    cases l with
    | zero =>
      rw [h₀,sub_zero,Abstract.prepend_before _ _ one_pos]
      exact (AtZero.bound F G.links.input n hz).trans (le_mul_of_one_le_left hd h₁)
    | succ i =>
      have hread : finalValue A g m n (i+1) j z =
          result A g m (n+1) i (sourceAt P.L (scalingDimension ε) j 1) w := by
        rw [finalValue_step,result,hw]; rfl
      rw [hread,Nat.add_comm i 1,Abstract.prepend_at,Abstract.prepend_at]
      exact he i
  have hq'' := hq'.joined p h₀ bound
  rw [Abstract.prepend_before _ _ one_pos,Abstract.prepend_before _ _ one_pos] at hq''
  have hprice : t*d ≤ b := by
    have hreach := reach_bound P.odd.pos (2*(blocks r).card) 0 x 0 (by omega)
    have hp := start_pos D P M r
    have hn := ha.1
    have hh : 0 ≤ Abstract.reach P.L ‖x‖ 0 := by unfold Abstract.reach; positivity
    calc
      _ ≤ t*(startPrice D P M r *
          (reachPrice (2*(blocks r).card) * Abstract.reach P.L ‖x‖ 0) * a) := by
        unfold d shiftSize; gcongr
      _ = mobileShiftPrice D U M T r * a * Abstract.reach P.L ‖x‖ 0 :=
        by unfold mobileShiftPrice t; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn) hh
  exact hq''.mono hprice hprice

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
