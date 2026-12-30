import ConformalPhi4.WardPointCovers

/-! The fourth contraction with the actual point representative
collected on each small cover. -/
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

def pointCost (P : Plan N) := (pointField P + pointStar P) * movingPrice P

lemma pointCost_pos (P : Plan N) : 0 < pointCost P :=
  mul_pos (add_pos (point_prices P).1 (point_prices P).2) (movingPrice_pos P)

def pointRate (P : Plan N) (ε : ℝ) :=
  Volume.oddPrice P.c P.G P.K₀ * (P.L:ℝ)^(-(scalingDimension ε + 1))

lemma pointRate_pos (P : Plan N) (ε : ℝ) : 0 < pointRate P ε :=
  mul_pos (oddPrice_pos P.kp) (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _)

def pointLoss (P : Plan N) (B ε : ℝ) :=
  2 * pointRate P ε + (freePrice B + pointCost P) * ε^(1/4:ℝ)

namespace PointCovers

include H hy hm in
theorem price (v : A.V y) :
    let z := U.column v - U.predictor v
    Anchored.size z ≤ pointCost P * ε^(1/2:ℝ) * Anchored.size v ∧
    A.combined z ≤ pointCost P * ε^(1/2:ℝ) * A.combined v := by
  intro z
  obtain ⟨hf,ht⟩ := H.moving_price hm hy true k v
  have h₀ := U.gap_cost hy v
  rw [Real.sqrt_eq_rpow] at h₀
  have hh := A.radius_pos
  have ht' := zero_lt_one.trans_le A.ref_one
  have he := A.S.small.range.1
  have he' : ε ≤ 1 := A.S.small.range.2.trans (by norm_num)
  have hε : ε^2 ≤ ε^(1/2:ℝ) := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by norm_num)
  have hF := (point_prices P).1
  have hT := (point_prices P).2
  have hM := movingPrice_pos P
  have h₁ : Anchored.size z ≤ pointCost P * ε^(1/2:ℝ) * Anchored.size v := by
    refine h₀.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hT.le) (by positivity : 0 ≤ ε^(1/2:ℝ))) hf
      (sum_nonneg (fun X _ => mul_nonneg (boxPower_pos _ _).le
        (mul_nonneg hh.le (abs_nonneg _)))) (by positivity)).trans_eq ?_)
    unfold pointCost; ring
  refine ⟨h₁,max_le ?_ ?_⟩
  · refine h₀.2.trans ((mul_le_mul (mul_le_mul (le_add_of_nonneg_left hF.le) hε
      (sq_nonneg _) (by positivity)) ht
      (sum_nonneg (fun X _ => mul_nonneg (boxPower_pos _ _).le
        (mul_nonneg ht'.le (abs_nonneg _)))) (by positivity)).trans_eq ?_)
    unfold pointCost; ring
  have hp := pointCost_pos P
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

include H hy hv hm hL hz in
lemma after_point (hp : Parity A (-1) v.val) :
    Anchored.size (E.main v - U.predictor v) ≤ pointRate P ε * Anchored.size v ∧
      A.combined (E.main v - U.predictor v) ≤ 2 * pointRate P ε * A.combined v := by
  obtain ⟨o,_,ho⟩ := E.realize v
  have hv' : values (A.representative v) = v.val := rep_eq _
  have hp' : Parity A (-1) (values (A.representative v)) := by rw [hv']; exact hp
  obtain ⟨hf,ht⟩ := Volume.odd_at hL hm.1.1 hm.1.2 A g m H k _ _ (rep_input hy v)
    hp' y (mem_singleton_self _) z hz false (by simp [Centered]) o.K o.line
  let f := o.line.bare - oddPart A g m k (A.representative v) y z hz false
  have he : (E.main v - U.predictor v).val = toFineLayer P.L f := by
    unfold f
    rw [Submodule.coe_sub,ho,o.main_eq,U.predictor_val,map_sub,moving_linear hy hv hz]; rfl
  exact transfer_at v _ f he (pointRate_pos P ε).le hf ht hm

include H hy hv hm hL hz in
theorem bounds (hp : Parity A (-1) v.val) :
    Anchored.size (E.free v - U.column v) ≤ pointLoss P B ε * Anchored.size v ∧
      A.combined (E.free v - U.column v) ≤ pointLoss P B ε * A.combined v := by
  obtain ⟨hf,ht⟩ := U.after_point H hm hy hv E hL hz hp
  have h := U.price H hm hy v
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hc := pointCost_pos P
  have hn := pointRate_pos P ε
  have he : E.free v-U.column v = E.free v-E.main v +
      ((E.main v-U.predictor v) + -(U.column v-U.predictor v)) := by abel
  rw [he]
  constructor
  · refine (map_add_le_add _ _ _).trans ((add_le_add le_rfl (map_add_le_add _ _ _)).trans ?_)
    rw [map_neg_eq_map]
    exact rest_num (apply_nonneg Anchored.size v) hc.le hn.le (E.err_h v) hf h.1 le_rfl hε hε'
  · have hs := Real.rpow_le_rpow_of_exponent_ge hε hε'
      (by norm_num : (1/4:ℝ) ≤ 1/2)
    have hh := h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc.le)
      (combined_nn _))
    refine (combined_add _ _).trans ((add_le_add (moving_error hm E v)
      ((combined_add _ _).trans (add_le_add ht ((combined_neg _).trans_le hh)))).trans_eq ?_)
    unfold pointLoss; ring

end PointCovers
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
