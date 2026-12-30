import ConformalPhi4.WardBulkDisplacement
import ConformalPhi4.WardBulkGrid

/-! A single integrable majorant for arbitrary block directions at
a fixed depth, with no spare power required on the original remainder. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)

variable {q : ℝ} (hf : TestAt x R M f) (hr' : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
open MobileSource

def fixedPrice (D : DCutoff) (U : PairPlan P) (C R M T : ℝ) (r l : ℕ) :=
  floorPrice D R M *
    ((disconnectPrice U C T l + shiftRate U C T l) * startPrice D P M r) *
      reachPrice (2*(blocks r).card)

lemma fixedPrice_pos (D : DCutoff) (U : PairPlan P) (R M T : ℝ) (r l : ℕ) (hc : 0 < C) :
    0 < fixedPrice D U C R M T r l := by
  have hf : 0 < floorPrice D R M := Real.exp_pos _
  have := disconnect_pos U hc T l
  have := shiftRate_pos U hc T l
  have := start_pos D P M r
  unfold fixedPrice reachPrice; positivity

lemma fixed_read_calc {c d a b K u v e s q : ℝ} (hK : 0 < K)
    (hh : 1 ≤ K*|d|) (h₁ : |a-d*c| ≤ u*e*s*q) (h₂ : |b| ≤ v*e*(s*q)) :
    |(a+b)/d - c| ≤ K*((u+v)*s)*e*q := by
  have hn : d ≠ 0 := by intro h; rw [h,abs_zero,mul_zero] at hh; linarith
  let z := (a+b)/d-c
  have he : d*z = (a-d*c)+b := by unfold z; rw [mul_sub,mul_div_cancel₀ _ hn]; ring
  refine (le_mul_of_one_le_left (abs_nonneg z) hh).trans ?_
  rw [mul_assoc,← abs_mul,he]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hK.le).trans_eq ?_
  ring

variable (h : BoundedTest R M f) (hD : MobileFloor A g m)
include G hr' hm h hD in
theorem Context.fixed_read (n l : ℕ) (x : R3) (v : A.RealV) :
    |reading A g m n l r (-x) (recenter f h.compact x) v| ≤
      fixedPrice D U C R M T r l * Abstract.reach P.L ‖x‖ l * Anchored.size v.val := by
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hj := recenter_test h x
  have hJ := (hj.encloses hr').located hj.bounded.compact
  have hT := (recenter_mass f h.compact x).trans_le hm
  obtain ⟨hv,hb,_,w,he,hw⟩ := mobile_seed F.critical F.small.1.1 F.units h₀ hj hr' n
  rw [← he] at hv hb
  have h₁ := G.disconnected (x := -x) (r := r) n l 0 hJ hT hw hv
    (start_pos D P M r).le hb v
  rw [he,zero_add] at h₁
  have h₂ := G.fixed_contact hj hr' hT n l v
  have hl := fixed_read_calc (show 0 < floorPrice D R M from Real.exp_pos _) (hD h hr' n l x) h₁ h₂
  rw [fixedReach,norm_neg,← mul_assoc _ (reachPrice _)] at hl
  exact hl

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
