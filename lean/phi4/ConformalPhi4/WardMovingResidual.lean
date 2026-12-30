import ConformalPhi4.WardMovingUnits

/-! The first row after subtraction of one unit per cover. The output
estimate is uniform in the original location of the source. -/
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
variable (U : CoverUnits A g m k y)

include hm in
theorem moving_error (v : A.V y) :
    A.combined (E.free v - E.main v) ≤
      freePrice B * ε^(1/4:ℝ) * A.combined v := by
  have he := A.S.small.range.1
  have hs := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₁ : ε ≤ ε^(1/4:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge he hs (by norm_num))
  rw [freePrice]
  apply max_le
  · refine (E.err_star v).trans ?_
    have ht := mul_le_mul (mul_le_mul (le_abs_self B) h₁ he.le (abs_nonneg _))
      (mixed_bound v hm) (mix_nonneg v) (by positivity)
    exact ht.trans_eq (by ring)
  · have hb := (E.err_h v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) (apply_nonneg _ _))
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg ε)).trans ?_
    have ht : ε^2 * Anchored.size v ≤ A.combined v := le_max_right _ _
    have hp : 0 ≤ |B| * ε^(1/4:ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_left ht hp,mul_nonneg hp (combined_nn v)]


def regionCost (P : Plan N) := (regionField P + regionStar P) * movingPrice P

lemma regionCost_pos (P : Plan N) : 0 < regionCost P :=
  mul_pos (add_pos (region_pos P).1 (region_pos P).2) (movingPrice_pos P)

def regionRate (P : Plan N) (B ε γ : ℝ) :=
  2 * constantRate P γ + (freePrice B + regionCost P) * ε^(1/4:ℝ)

namespace CoverUnits

def remainder (U : CoverUnits A g m k y) (E : Operators A g m C B k y) (v : A.V y) :=
  E.free v - U.subtractors (A.movingCoeff g m k false v)

include H hy hm in
theorem price (v : A.V y) :
    let a := A.movingCoeff g m k false v
    let z := U.subtractors a - U.predictors a
    Anchored.size z ≤ regionCost P * ε^(1/2:ℝ) * Anchored.size v ∧
    A.combined z ≤ regionCost P * ε^(1/2:ℝ) * A.combined v := by
  intro a z
  obtain ⟨hf,ht⟩ := H.moving_price hm hy false k v
  have h₀ := U.difference_cost hy a
  have he := A.S.small.range.1
  have he' : ε ≤ 1 := A.S.small.range.2.trans (by norm_num)
  have hε : ε^2 ≤ ε^(1/2:ℝ) := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by norm_num)
  have hF := (region_pos P).1
  have hT := (region_pos P).2
  have hM := movingPrice_pos P
  have h₁ : Anchored.size z ≤ regionCost P * ε^(1/2:ℝ) * Anchored.size v := by
    refine h₀.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hT.le) (by positivity : 0 ≤ ε^(1/2:ℝ))) hf
      (sum_nonneg (fun X _ => mul_nonneg (boxPower_pos _ _).le
        (mul_nonneg zero_le_one (abs_nonneg _)))) (by positivity)).trans_eq ?_)
    unfold regionCost; ring
  refine ⟨h₁,max_le ?_ ?_⟩
  · refine h₀.2.trans ((mul_le_mul (mul_le_mul (le_add_of_nonneg_left hF.le) hε
      (sq_nonneg _) (by positivity)) ht
      (sum_nonneg (fun X _ => mul_nonneg (boxPower_pos _ _).le
        (mul_nonneg zero_le_one (abs_nonneg _)))) (by positivity)).trans_eq ?_)
    unfold regionCost; ring
  have hp := regionCost_pos P
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

include H hy hv hm hL in
theorem bounds {γ : ℝ}
    (hγ : γ = scalingDimension ε ∨ Anchored.even v = v ∧ γ = 2*scalingDimension ε) :
    Anchored.size (U.remainder E v) ≤ regionRate P B ε γ * Anchored.size v ∧
      A.combined (U.remainder E v) ≤ regionRate P B ε γ * A.combined v := by
  let a := A.movingCoeff g m k false v
  let z := U.predictors a
  let w := U.subtractors a
  obtain ⟨hf,ht⟩ := H.after_scalar hm hy hv E hL (U.predictor_val v) hγ
  have hp := U.price H hm hy v
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hc := regionCost_pos P
  have hn := constantRate_pos P γ
  have he : U.remainder E v = E.free v-E.main v + ((E.main v-z) + -(w-z)) := by
    change E.free v-w = _; abel
  rw [he]
  constructor
  · refine (map_add_le_add _ _ _).trans ((add_le_add le_rfl (map_add_le_add _ _ _)).trans ?_)
    rw [map_neg_eq_map]
    exact rest_num (apply_nonneg Anchored.size v) hc.le hn.le (E.err_h v) hf hp.1 le_rfl hε hε'
  · have hs := Real.rpow_le_rpow_of_exponent_ge hε hε'
      (by norm_num : (1/4:ℝ) ≤ 1/2)
    have hh := hp.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc.le)
      (combined_nn _))
    refine (combined_add _ _).trans ((add_le_add (moving_error hm E v)
      ((combined_add _ _).trans (add_le_add ht ((combined_neg _).trans_le hh)))).trans_eq ?_)
    unfold regionRate; ring

end CoverUnits
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
