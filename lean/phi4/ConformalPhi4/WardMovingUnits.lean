import ConformalPhi4.WardMovingTransfer
import ConformalPhi4.WardPointReach

/-! The list of units used for scalar subtraction when the anchor
moves. Every unit contains the same new anchor. -/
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
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)

structure CoverUnits (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) where
  unit : Finset Blk → A.V (parentMark P.L y)
  pure : Finset Blk → A.V (parentMark P.L y)
  exact_unit : ∀ X ∈ Flow.sm P.L y, (unit X).val = unitMark A g m (k+1) (nextRegion P.L X)
  exact_pure : ∀ X ∈ Flow.sm P.L y,
    (pure X).val = BMS.Unit.pureWeight (A.preWeight g m k) (nextRegion P.L X)
  real : ∀ X ∈ Flow.sm P.L y, RealData (unit X).val
  even : ∀ X ∈ Flow.sm P.L y, Anchored.even (unit X) = unit X
  high : ∀ X ∈ Flow.sm P.L y, Anchored.size (unit X-pure X) ≤
    boxPower P (nextRegion P.L X) * (regionField P * ε^(1/2:ℝ))
  low : ∀ X ∈ Flow.sm P.L y, Anchored.starNorm (unit X-pure X) ≤
    boxPower P (nextRegion P.L X) * (regionStar P * ε^2)

include H hr hu hy in
theorem Critical.cover_units (k : ℕ) : Nonempty (CoverUnits A g m k y) := by
  have h (X : Finset Blk) (hx : X ∈ Flow.sm P.L y) :=
    H.region_unit hr hu (next_poly (small_legal (P := P) hy hx).1)
      (next_mem P.L (small_legal (P := P) hy hx).2.2)
      ((next_card _ _).trans (small_legal (P := P) hy hx).2.1) k
  choose! u v h₁ h₂ h₃ h₄ h₅ h₆ using h
  exact ⟨⟨u,v,h₁,h₂,h₃,h₄,h₅,h₆⟩⟩

lemma box_next (P : Plan N) (hX : IsPoly P.L 0 X) :
    boxPower P (nextRegion P.L X) = boxPower P (cover P.L X) := by
  have he : (nextRegion P.L X).card = (cover P.L X).card :=
    le_antisymm card_image_le (by
      have h : ((cover P.L X).image (blockAtLayer 0)).image (blockAtLayer 1) = cover P.L X :=
        image_blockAtLayer_image (cover_poly P.odd hX).2 0
      exact (congrArg Finset.card h.symm).trans_le card_image_le)
  rw [boxPower,boxPower,he]

namespace CoverUnits
variable (U : CoverUnits A g m k y)

def subtractors (U : CoverUnits A g m k y) (a : Finset Blk → ℝ) :=
  ∑ X ∈ Flow.sm P.L y, a X • U.unit X

def predictors (U : CoverUnits A g m k y) (a : Finset Blk → ℝ) :=
  ∑ X ∈ Flow.sm P.L y, a X • U.pure X

theorem predictor_val (v : A.V y) :
    (U.predictors (A.movingCoeff g m k false v)).val = A.coarseScalar g m k v := by
  rw [predictors,Submodule.coe_sum,coarseScalar]
  refine sum_congr rfl fun X hX => ?_
  rw [Submodule.coe_smul_of_tower,U.exact_pure X hX]

theorem subtractor_even (a : Finset Blk → ℝ) :
    Anchored.even (U.subtractors a) = U.subtractors a := by
  rw [subtractors,map_sum]
  exact sum_congr rfl fun X hX => by rw [map_smul,U.even X hX]

theorem subtractor_real (a : Finset Blk → ℝ) : RealData (U.subtractors a).val := by
  change U.subtractors a ∈ A.realSpace _
  exact Submodule.sum_mem _ (fun X hX => Submodule.smul_mem _ _ (U.real X hX))

lemma sum_size {V : Type} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V) (S : Finset (Finset Blk))
    (u v : Finset Blk → V) (a : Finset Blk → ℝ) :
    p ((∑ X ∈ S, a X • u X) - ∑ X ∈ S, a X • v X) ≤
      ∑ X ∈ S, |a X| * p (u X-v X) := by
  rw [← sum_sub_distrib]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    rw [sum_insert hz,sum_insert hz]
    refine (map_add_le_add _ _ _).trans (add_le_add ?_ ih)
    rw [← smul_sub,map_smul_eq_mul,Real.norm_eq_abs]

include hy in
lemma difference_cost (a : Finset Blk → ℝ) :
    Anchored.size (U.subtractors a-U.predictors a) ≤
      regionField P * ε^(1/2:ℝ) * spent P y a 1 ∧
    Anchored.starNorm (U.subtractors a-U.predictors a) ≤
      regionStar P * ε^2 * spent P y a 1 := by
  have h₁ := sum_size (V := A.V (parentMark P.L y)) Anchored.size (Flow.sm P.L y) U.unit U.pure a
  have h₂ := sum_size (V := A.V (parentMark P.L y)) Anchored.starNorm (Flow.sm P.L y) U.unit U.pure a
  unfold spent
  rw [mul_sum,mul_sum]
  refine ⟨h₁.trans (sum_le_sum fun X hX => ?_),h₂.trans (sum_le_sum fun X hX => ?_)⟩
  · refine (mul_le_mul_of_nonneg_left (U.high _ hX) (abs_nonneg _)).trans_eq ?_
    rw [box_next P (small_legal (P := P) hy hX).1]; ring
  · refine (mul_le_mul_of_nonneg_left (U.low _ hX) (abs_nonneg _)).trans_eq ?_
    rw [box_next P (small_legal (P := P) hy hX).1]; ring

end CoverUnits
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
