import ConformalPhi4.WardPointRestore

/-! The projected odd column is a sum of point insertions collected
on the actual covers. The whole sum will be charged only once. -/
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
open BMS.Spatial
variable {z : E3} (hz : z ∈ cube y.pos)

structure PointCovers (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) where
  mark : Finset Blk → A.V (parentMark P.L y)
  pure : Finset Blk → A.V (parentMark P.L y)
  exact_mark : ∀ X ∈ Flow.sm P.L y, (mark X).val = contact A g m (k+1) (nextRegion P.L X)
    (A.wickData g m (k+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z) .linear)
  exact_pure : ∀ X ∈ Flow.sm P.L y, (pure X).val =
    BMS.Unit.pureWeight (A.movingCell g m k y z) (nextRegion P.L X)
  real : ∀ X ∈ Flow.sm P.L y, RealData (mark X).val
  parity : ∀ X ∈ Flow.sm P.L y, Parity A (-1) (mark X).val
  high : ∀ X ∈ Flow.sm P.L y, Anchored.size (mark X-pure X) ≤
    boxPower P (nextRegion P.L X) * (pointField P * Real.sqrt ε * A.S.rg.h)
  low : ∀ X ∈ Flow.sm P.L y, Anchored.starNorm (mark X-pure X) ≤
    boxPower P (nextRegion P.L X) * (pointStar P * ε^2 * A.S.rg.t)

include H hr hu hm hy hz in
theorem Critical.point_covers (k : ℕ) : Nonempty (PointCovers A g m k y z) := by
  have hp : (P.L:ℝ)⁻¹ • z ∈ cube (parentMark P.L y).pos := shrink_cube P.odd y ⟨_,hz,rfl⟩
  have h (X : Finset Blk) (hx : X ∈ Flow.sm P.L y) :=
    H.point_restore hr hu (next_poly (small_legal (P := P) hy hx).1)
      (next_mem P.L (small_legal (P := P) hy hx).2.2)
      ((next_card _ _).trans (small_legal (P := P) hy hx).2.1) hm hp k
  choose! u v h₁ h₂ h₃ h₄ h₅ h₆ using h
  exact ⟨⟨u,v,h₁,h₂,h₃,h₄,h₅,h₆⟩⟩

def pointCoeff (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.V y) (X) :=
  A.movingCoeff g m k true v X * Wick.rate P.L ε .linear

namespace PointCovers
variable (U : PointCovers A g m k y z)

def column (v : A.V y) := ∑ X ∈ Flow.sm P.L y, A.pointCoeff g m k v X • U.mark X
def predictor (v : A.V y) := ∑ X ∈ Flow.sm P.L y, A.pointCoeff g m k v X • U.pure X

lemma predictor_val (v : A.V y) : (U.predictor v).val = A.movingRow g m k v z := by
  rw [predictor,Submodule.coe_sum,movingRow]
  refine sum_congr rfl fun X hX => ?_
  rw [Submodule.coe_smul_of_tower,U.exact_pure X hX]; rfl

lemma column_val (v : A.V y) :
    (U.column v).val = ∑ X ∈ Flow.sm P.L y, A.pointCoeff g m k v X •
      contact A g m (k+1) (nextRegion P.L X)
        (A.wickData g m (k+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z) .linear) := by
  rw [column,Submodule.coe_sum]
  exact sum_congr rfl fun X hX => by rw [Submodule.coe_smul_of_tower,U.exact_mark X hX]

lemma column_real (v : A.V y) : RealData (U.column v).val := by
  change U.column v ∈ A.realSpace _
  exact Submodule.sum_mem _ (fun X hX => Submodule.smul_mem _ _ (U.real X hX))

lemma column_odd (v : A.V y) : Parity A (-1) (U.column v).val := by
  intro Z φ
  rw [column,Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun X hX => ?_
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,U.parity X hX Z φ,neg_one_mul,smul_neg]

lemma abs_coeff (v : A.V y) (X : Finset Blk) :
    |A.pointCoeff g m k v X| ≤ |A.movingCoeff g m k true v X| := by
  have hs := shell_bounds A
  unfold Abstract.shell at hs
  rw [pointCoeff,abs_mul,rate,Power.degree,pow_one,abs_of_pos hs.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hs.2.le

include hy in
lemma gap_cost (v : A.V y) :
    let a := A.movingCoeff g m k true v
    Anchored.size (U.column v-U.predictor v) ≤
      pointField P * Real.sqrt ε * spent P y a A.S.rg.h ∧
    Anchored.starNorm (U.column v-U.predictor v) ≤
      pointStar P * ε^2 * spent P y a A.S.rg.t := by
  intro a
  have h₁ := CoverUnits.sum_size Anchored.size (Flow.sm P.L y) U.mark U.pure (A.pointCoeff g m k v)
  have h₂ := CoverUnits.sum_size Anchored.starNorm (Flow.sm P.L y) U.mark U.pure (A.pointCoeff g m k v)
  unfold spent
  rw [mul_sum,mul_sum]
  refine ⟨h₁.trans (sum_le_sum fun X hX => ?_),h₂.trans (sum_le_sum fun X hX => ?_)⟩
  · refine (mul_le_mul (abs_coeff v X) (U.high _ hX) (apply_nonneg _ _) (abs_nonneg _)).trans_eq ?_
    rw [box_next P (small_legal (P := P) hy hX).1]; unfold a; ring
  · refine (mul_le_mul (abs_coeff v X) (U.low _ hX) (apply_nonneg _ _) (abs_nonneg _)).trans_eq ?_
    rw [box_next P (small_legal (P := P) hy hX).1]; unfold a; ring

end PointCovers
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
