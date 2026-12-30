import ConformalPhi4.WardConstantProjection
import ConformalPhi4.WardConstantChange
import ConformalPhi4.WardConstantCost

/-! Common constant and remainder coefficients after changing the
representative. These inequalities use the real-valued anchored space. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3800000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} (hv : RealData v.val)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)

def restPrice (P : Plan N) (B : ℝ) :=
  freePrice B + scalarPrice P * (fieldSwap P + unitSwap P)

def restRate (P : Plan N) (B ε γ : ℝ) :=
  2 * constantRate P γ + restPrice P B * ε^(1/4:ℝ)

def constantRest (E : Operators A g m C B k Δ₀) (u : A.V Δ₀) : Module.End ℝ (A.V Δ₀) :=
  E.central - (A.scalarMap g m k).smulRight u

lemma rest_apply (u v : A.V Δ₀) : constantRest E u v = E.central v - A.scalarMap g m k v • u := by
  simp [constantRest]

lemma center_error (v : A.V Δ₀) :
    Anchored.size (E.central v - centerMain E v) ≤ B * ε^(1/4:ℝ) * Anchored.size v := by
  have ht := (move_size (parent_origin P) (E.free v - E.main v)).1
  rw [map_sub] at ht
  exact ht.trans_le (E.err_h v)

lemma scaled_size (a : ℝ) (r u : A.V Δ₀) :
    Anchored.size (a • r - a • u) = |a| * Anchored.size (u-r) := by
  rw [scalar_diff,map_smul_eq_mul,Real.norm_eq_abs,← neg_sub u,map_neg_eq_map]

lemma scaled_mix (a : ℝ) (r u : A.V Δ₀) :
    A.combined (a • r - a • u) = |a| * A.combined (u-r) := by
  rw [scalar_diff,combined_smul,Real.norm_eq_abs,← neg_sub u,combined_neg]

lemma rest_num {a x y d r b c t : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hx : x ≤ b * ε^(1/4:ℝ) * a)
    (hy : y ≤ r * a) (ht : t ≤ d * ε^(1/2:ℝ) * a) (hc : d ≤ c)
    (he : 0 < ε) (he' : ε ≤ 1) :
    x + (y+t) ≤ (2*r + (freePrice b + c)*ε^(1/4:ℝ))*a := by
  have hu := Real.rpow_le_rpow_of_exponent_ge he he' (by norm_num : (1/4:ℝ) ≤ 1/2)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show b ≤ freePrice b by unfold freePrice; linarith [le_abs_self b,abs_nonneg b])
    (show 0 ≤ ε^(1/4:ℝ) by positivity)) ha
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hc hu (by positivity) (hd.trans hc)) ha
  linarith only [hx,hy,ht,h₁,h₂,mul_nonneg hr ha]

include hv H hr hm hL E in
theorem Critical.constant_rest (hs : UnitsSmall P ε)
    {u : A.V Δ₀} (hu : A.IsUnit g m (k+1) u) {γ : ℝ}
    (hγ : γ = scalingDimension ε ∨ Anchored.even v = v ∧ γ = 2 * scalingDimension ε) :
    Anchored.size (constantRest E u v) ≤ restRate P B ε γ * Anchored.size v ∧
    A.combined (constantRest E u v) ≤ restRate P B ε γ * A.combined v := by
  obtain ⟨r,he,hc⟩ := H.change_unit hr hs hu
  have hd := H.unit_field hr hu he hs
  obtain ⟨h₁,h₂⟩ := H.constant_bound hv hm hL E he hγ
  obtain ⟨h₃,h₄⟩ := H.scalar_cost hm k v
  let a := A.scalarMap g m k v
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hp := scalarPrice_pos P
  have hu' := unitSwap_pos P
  have hf := fieldSwap_pos P
  rw [rest_apply]
  constructor
  · have heq : E.central v - a • u = E.central v - centerMain E v +
        (centerMain E v - a • r + (a • r - a • u)) := by abel
    change Anchored.size (E.central v - a • u) ≤ _
    rw [heq]
    refine (map_add_le_add _ _ _).trans ((add_le_add le_rfl (map_add_le_add _ _ _)).trans ?_)
    refine rest_num (d := scalarPrice P * fieldSwap P) (apply_nonneg _ _) (by positivity)
      (constantRate_pos P γ).le (center_error E v) h₁ ?_ ?_ hε hε'
    · rw [scaled_size]
      exact (mul_le_mul h₄ hd (apply_nonneg _ _) (mul_nonneg hp.le (apply_nonneg _ _))).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu'.le) hp.le
  · have hb : A.combined (a • r - a • u) ≤ scalarPrice P * unitSwap P * ε * A.combined v := by
      rw [scaled_mix]
      exact (mul_le_mul h₃ hc (combined_nn _) (mul_nonneg hp.le (combined_nn _))).trans_eq (by ring)
    refine (chain_cost E hm h₂ hb).trans ?_
    apply mul_le_mul_of_nonneg_right _ (combined_nn _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hf.le) hp.le)) (by positivity))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
