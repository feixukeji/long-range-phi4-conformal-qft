import ConformalPhi4.WardMobileRead

/-! Balance of the moving first insertion paired with the free point.
The different coarse covers enter only through the sum of contacts. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk} (hy : y.lev = 0)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hj : Located X j) {a : ℝ}
variable (ht : mass j ≤ T) (hT : 0 ≤ T)
  (W : MobileStep A g m C B k y X j (sourceBound U.src T))
  (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
  (v : A.RealV) (hv : Spare v.val a)
variable (H : MobileLaws A g m) {p : E3 → ℝ} (hp : Located (nextRegion P.L X) p)
  (ht' : mass p ≤ T)

include G H hX hx hw hp ht' hv in
theorem MobileStep.balance (c : ℝ) (l : ℕ) :
    let N := fun z => mobilePair A g m (k+1) l p z v.val.val
    let S := mobileSingle A g m (k+1) l p (nextRegion P.L X) v.val.val
    let z := unitMark A g m k X
    N (shellImage A g m k j w.val.val) + c*N (shellImage A g m k j z) =
      N (W.update c w.val).val +
      (W.scalar w.val*S - finalValue A g m (k+1) l p (collectedSum A g m k w.val v.val.val)) +
      c*N (shellImage A g m k 0 z) := by
  intro N' S z
  obtain ⟨R,_,hR,_⟩ := G.mobile_forms (y := Δ₀) rfl hp.1 ht' (k+1) l
  obtain ⟨_,L,_,hL⟩ := G.mobile_forms (y := parentMark P.L y) rfl hp.1 ht' (k+1) l
  obtain ⟨t,he⟩ := G.center_sum (hX.2 _ hx) w v hv k
  have h := W.removed_pair G hX hx H hp w hw l v t hv he L hL R hR
  rw [hR,he] at h
  have h₁ := congrArg (fun u => L u v) (W.projected F w c)
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at h₁
  rw [eq_sub_of_add_eq h] at h₁
  simp only [hL,W.Q.action_eq,other_formula,W.exact_unit] at h₁
  exact h₁

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
