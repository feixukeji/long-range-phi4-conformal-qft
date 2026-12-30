import ConformalPhi4.WardWickBudget

/-! Numerical constants in the column bounds, uniform in ε. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}

def ceiling (k b : ℝ) := (1+b) + k + 6*k*(1+b) + 3*k^2

theorem ceiling_pos {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) : 0 < ceiling k b := by
  unfold ceiling; positivity

lemma pow_four {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : 0 ≤ h) (hb : a*h^4 ≤ b) (j : ℕ) (hj : j ≤ 4) : a*h^j ≤ 1+b := by
  rcases le_total h 1 with hl|hl
  · refine (mul_le_of_le_one_right ha (pow_le_one₀ hh hl)).trans ?_
    linarith [show 0 ≤ a*h^4 by positivity]
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hj) ha).trans
      (hb.trans (le_add_of_nonneg_left zero_le_one))

theorem cost_bound {a b v k : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h)
    (hb : a*h^4 ≤ b) (hv : |v| ≤ k) (j : Power) :
    ENNReal.ofReal a * j.cost v h ≤ ENNReal.ofReal (ceiling k b) := by
  have hk := (abs_nonneg _).trans hv
  have hb' := (show 0 ≤ a*h^4 by positivity).trans hb
  have h₁ := pow_four ha ha' hh hb 1 (by decide)
  have h₂ := pow_four ha ha' hh hb 2 (by decide)
  rw [pow_one] at h₁
  have hR : a * |v| ≤ k := (mul_le_of_le_one_left (abs_nonneg _) ha').trans hv
  have hS : a * (|6*v| * h^2) ≤ 6*k*(1+b) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) h₂ (by positivity) (by positivity)
  have hT : a * |3*v^2| ≤ 3*k^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_pow]
    exact (mul_le_of_le_one_left (by positivity) ha').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv _) (by norm_num))
  have hU : 0 ≤ 6*k*(1+b) := by positivity
  have hV : 0 ≤ 3*k^2 := by positivity
  have ht := ceiling_pos hk hb'
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (j.cost_fin _ _)) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal ht.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ceiling]
  cases j <;> simp (disch := finiteness) only [Power.cost,ENNReal.toReal_add,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal (abs_nonneg _),Complex.norm_real,Real.norm_eq_abs] <;>
    linarith only [h₁,h₂,hR,hS,hT,hU,hV,hk,hb,hb']

lemma radius_four {c a b g : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hg : b*a ≤ g) : a * (activityRadius c g)^4 ≤ c^4/b := by
  have hp := (mul_pos hb ha).trans_le hg
  unfold activityRadius
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ hp hb]
  linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ c^4 by positivity)]

theorem live_cost {c a b g v k : ℝ} (hc : 0 < c) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hg : b*a ≤ g) (hv : |v| ≤ k) (j : Power) :
    ENNReal.ofReal a * j.cost v (activityRadius c g) ≤ ENNReal.ofReal (ceiling k (c^4/b)) :=
  cost_bound ha.le ha' (mul_pos hc (Real.rpow_pos_of_pos ((mul_pos hb ha).trans_le hg) _)).le
    (radius_four hc ha hb hg) hv j

theorem reference_cost {v k : ℝ} (hl : (1:ℝ) ≤ L) (he : e ≤ 1) (hv : |v| ≤ k) (j : Power) :
    j.cost v (referenceRadius L e) ≤ ENNReal.ofReal (ceiling k ((L:ℝ)^4)) := by
  have ht : referenceRadius L e ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hl (show (3+e)/4 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hp : 0 ≤ referenceRadius L e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa using cost_bound zero_le_one le_rfl hp ((one_mul _).trans_le (pow_le_pow_left₀ hp ht 4)) hv j

end
end ConformalPhi4.BMS.Wick
