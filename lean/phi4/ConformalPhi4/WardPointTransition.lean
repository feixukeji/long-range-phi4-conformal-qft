import ConformalPhi4.WardPointMargin

/-! Noncentral odd recurrence. All errors are in the physical
anchored spaces, and the leading coefficient is a sum over small
covers with a uniform one-eighth bound. -/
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
variable (U : PointCovers A g m k y z)

include H hy hm in
lemma Critical.point_scalar (hP : PointWide P) (k : ℕ) (v : A.V y) :
    ∑ X ∈ Flow.sm P.L y, |A.pointCoeff g m k v X| ≤ Wick.rate P.L ε .linear / 8 * A.combined v := by
  have h₀ := (H.moving_price hm hy true k v).2
  have hc := P.L1
  have hM := movingPrice_pos P
  have ht : (P.L:ℝ)^5 * (∑ X ∈ Flow.sm P.L y, |A.movingCoeff g m k true v X|) ≤
      movingPrice P * A.combined v := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun X hX => ?_) h₀
    have hx := (small_legal (P := P) hy hX).2.2
    have hX₀ : (cover P.L X).Nonempty := ⟨_,mem_image_of_mem _ hx⟩
    have hh : (P.L:ℝ)^5 ≤ boxPower P (cover P.L X) :=
      pow_le_pow_right₀ hc.le (by have := card_pos.mpr hX₀; omega)
    exact mul_le_mul hh (le_mul_of_one_le_left (abs_nonneg _) A.ref_one)
      (abs_nonneg _) (boxPower_pos _ _).le
  let S := ∑ X ∈ Flow.sm P.L y, |A.movingCoeff g m k true v X|
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ : S ≤ A.combined v / 8 := by
    have h₂ := (mul_le_mul_of_nonneg_right hP hS).trans ht
    apply le_of_mul_le_mul_left _ hM
    change 8 * movingPrice P * S ≤ _ at h₂
    linarith only [h₂]
  have hR := rate_pos P .linear ε
  simp only [pointCoeff,abs_mul,abs_of_pos hR,← sum_mul]
  exact (mul_le_mul_of_nonneg_right h₁ hR.le).trans_eq (by ring)

include hy hm hL hz hv H in
theorem PointCovers.transition (hP : PointWide P) (hp : Parity A (-1) v.val) :
    let r := E.free v - U.column v
    RealData r.val ∧ Parity A (-1) r.val ∧
    Anchored.size r ≤ pointLoss P B ε * Anchored.size v ∧
    A.combined r ≤ pointLoss P B ε * A.combined v ∧
    |∑ X ∈ Flow.sm P.L y, A.pointCoeff g m k v X| ≤ Wick.rate P.L ε .linear / 8 * A.combined v := by
  intro r
  obtain ⟨hf,ht⟩ := U.bounds H hm hy hv E hL hz hp
  have hr : RealData r.val := (A.realSpace _).sub_mem (E.real H v hv) (U.column_real v)
  have he : Parity A (-1) (E.free v).val := pure_free H E (odd := true) v hp
  refine ⟨hr,?_,hf,ht,(abs_sum_le_sum_abs _ _).trans (H.point_scalar hm hy hP k v)⟩
  intro X φ
  simp only [r,Submodule.coe_sub,Pi.sub_apply,he X φ,U.column_odd v X φ,mul_sub]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
