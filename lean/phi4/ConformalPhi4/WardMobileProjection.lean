import ConformalPhi4.WardMobileLaws
import ConformalPhi4.WardMobileForms

/-! Scalar subtraction as an equality of real moving marks. -/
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
variable (H : MobileLaws A g m) {p : E3 → ℝ} (hp : Located (nextRegion P.L X) p)
  (W : MobileStep A g m C B k y X j (sourceBound U.src T))
  (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
namespace MobileStep

def unitAt (Y : Finset Blk) : RealAt A (parentMark P.L y) :=
  if h : Y ∈ Flow.sm P.L y then ⟨W.Z.unit Y,W.Z.real Y h⟩ else 0

lemma unitAt_val (h : Y ∈ Flow.sm P.L y) :
    (W.unitAt Y).val.val = unitMark A g m (k+1) (nextRegion P.L Y) := by
  rw [unitAt,dif_pos h]; exact W.Z.exact_unit _ h

def removed := ∑ Y ∈ Flow.sm P.L y, W.coeff w.val Y • W.unitAt Y

lemma removed_val :
    (W.removed w).val = W.Z.subtractors (W.coeff w.val) := by
  rw [removed,Submodule.coe_sum,CoverUnits.subtractors]
  refine sum_congr rfl fun Y hY => ?_
  rw [Submodule.coe_smul_of_tower,unitAt,dif_pos hY]

variable (F)
lemma projected (c : ℝ) :
    W.Q.action F W.E w + c • W.Q.action F W.E W.u =
      W.output F c w + W.removed w + c • other F.critical W.E rfl W.u := by
  apply Subtype.ext
  rw [Submodule.coe_add,Submodule.coe_add,Submodule.coe_add,removed_val]
  change W.E.free w.val + W.Q.map w.val + c • (W.E.free W.u.val + W.Q.map W.u.val) =
    W.update c w.val + W.Z.subtractors (W.coeff w.val) + c • W.E.free W.u.val
  unfold update CoverUnits.remainder coeff
  rw [map_add,map_smul,smul_add]
  abel

include hX hx hw hp in
lemma coeff_site (hY : Y ∈ Flow.sm P.L y) (h : W.coeff w.val Y ≠ 0) :
    IsPoly P.L 0 (nextRegion P.L Y) ∧ Located (nextRegion P.L Y) p := by
  have hsub : X ⊆ Y := by
    by_contra hn
    exact h (moving_off _ _ _ hw hn)
  exact ⟨next_poly (small_legal (P := P) (hX.2 _ hx) hY).1,
    located_subset (image_mono _ (image_mono _ hsub)) hp⟩

include H hX hx hw hp in
lemma unit_value (l : ℕ) (R : RealAt A (parentMark P.L y) →ₗ[ℝ] ℝ)
    (hR : ∀ u, R u = finalValue A g m (k+1) l p u.val.val) :
    R (W.removed w) = W.scalar w.val * mobileZ A g m (k+1) l p (nextRegion P.L X) := by
  rw [removed,map_sum,scalar,sum_mul]
  refine sum_congr rfl fun Y hY => ?_
  rw [map_smul,smul_eq_mul]
  by_cases h : W.coeff w.val Y = 0
  · rw [h,zero_mul,zero_mul]
  obtain ⟨h₁,h₂⟩ := W.coeff_site hX hx hp w hw hY h
  rw [hR,W.unitAt_val hY]
  exact congrArg (_ * ·) (H.unit _ _ _ _ _ h₁ (next_poly hX) h₂ hp)

end MobileStep
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
