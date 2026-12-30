import ConformalPhi4.WardFillPoint
import ConformalPhi4.WardGapRegion

/-! The point-monomial change of representative is an identity of
activities with the joint cover, before any evaluation at zero. -/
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
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open Ins Polymer BMS.Unit

lemma point_pure (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) :
    BMS.Unit.pureWeight (pointCell y z (A.physicalWeight g m k)) {y} =
      A.wickData g m k y z .linear := by
  funext Y
  by_cases h : Y = {y}
  · subst Y
    have he : BMS.Unit.pureWeight (pointCell y z (A.physicalWeight g m k)) {y} {y} =
        pointCell y z (A.physicalWeight g m k) y := pure_at (A := A)
    rw [he,wickData,at_anchor]
    exact funext fun φ => pointCell_eq _ _ _ φ
  rw [wickData,off h]
  funext φ; exact if_neg h

include hx in
lemma point_collect (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    {K : Family A} (hK : values K = A.bulkInput g m k) (z : E3) :
    contact A g m k X (A.wickData g m k y z .linear) =
      BMS.Unit.mark P.L (pointCell y z (A.physicalWeight g m k)) (avoid P.L y K) X := by
  let v := A.physicalWeight g m k
  let v' := pointCell y z v
  funext Y φ
  have he (l : Blk) (hl : l ≠ y) : BMS.Unit.cell v' φ l = BMS.Unit.cell v φ l := by
    simp only [BMS.Unit.cell,v',pointCell_off v hl]
  have hf : (fun W => readSub (avoid P.L y K) W φ) =
      outside (Tch P.L) {y} (fun W => readSub K W φ) := by
    funext W
    rw [outside]
    split
    · exact avoid_sub ‹_› φ
    · exact avoid_zero ‹_› φ
  have hw (l) : Complex.exp (-BMS.Unit.eval (potentialAt A g m k) φ {l}) = BMS.Unit.cell v φ l := by
    by_cases h : l ∈ Y
    · rw [BMS.Unit.eval,dif_pos (singleton_subset_iff.mpr h),BMS.Unit.cell,dif_pos h]; rfl
    rw [BMS.Unit.eval,dif_neg (mt singleton_subset_iff.mp h),BMS.Unit.cell,dif_neg h,neg_zero,Complex.exp_zero]
  have ha : BMS.Unit.eval (A.bulkInput g m k) φ = fun W => readSub K W φ := by
    rw [← hK]; rfl
  have hb (W) (hW : W ⊆ Y) : BMS.Unit.eval (A.wickData g m k y z .linear) φ W =
      if W = {y} then BMS.Unit.cell v' φ y else 0 := by
    rw [← point_pure,eval_pure φ hW,prod_singleton]
  have hm := eval_mark (L := P.L) (v := v') (K := avoid P.L y K) (B := X) φ subset_rfl
  rw [hf,BMS.Unit.eval,dif_pos subset_rfl] at hm
  rw [contact,Fill.join_eq subset_rfl,funext hw,ha]
  refine (Fill.join_congr (fun _ _ => rfl) (fun _ _ => rfl) hb X).trans ?_
  exact (Fill.collect_fixed (tch_refl P.odd.pos) (fun _ _ => tch_symm) hx he _ Y).trans hm.symm

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
