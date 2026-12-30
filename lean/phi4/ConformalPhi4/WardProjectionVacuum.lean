import ConformalPhi4.WardProjectionTaylor

/-! The reciprocal tilde weight at zero, and the factorization over fine cells. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}

theorem trace_zero (x : X) {r : E3} (hr : r ∈ cb x.val) :
    fieldTrace (0 : Field σ hσ X) x (zeroIndex 2) r = 0 := by
  have h := trace_scale (hσ := hσ) 0 (0 : Field σ hσ X) x (zeroIndex 2) (cb_sub_cube hr)
  rw [zero_smul,zero_mul] at h
  exact h

def densityZero (g m : ℂ) (c : ℝ) := 3*g*(c:ℂ)^2 - m*c

theorem potential_zero (g m : ℂ) (c : ℝ) :
    potential Set.univ g m c (0 : Field σ hσ X) = X.card * densityZero g m c := by
  unfold potential
  simp only [Set.univ_inter]
  have he (x : X) : (∫ r in cb x.val,
      g * (wick4 c (fieldTrace (0 : Field σ hσ X) x (zeroIndex 2) r) : ℂ) +
      m * (wick2 c (fieldTrace (0 : Field σ hσ X) x (zeroIndex 2) r) : ℂ)) = densityZero g m c := by
    refine Eq.trans (b := ∫ _r in cb x.val, densityZero g m c) ?_ ?_
    · refine setIntegral_congr_fun (cb_meas _) fun r hr => ?_
      rw [trace_zero x hr]
      unfold densityZero wick4 wick2; push_cast; ring
    · simp [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, cb_vol]
  simp_rw [he]
  simp

lemma inverse_weight (g m : ℂ) (c : ℝ) (hv : ‖densityZero g m c‖ ≤ Real.log 2) :
    ‖Complex.exp (potential Set.univ g m c (0 : Field σ hσ X))‖ ≤ 2^X.card := by
  rw [potential_zero,Complex.norm_exp,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  have h := (Complex.re_le_norm (densityZero g m c)).trans hv
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by norm_num)] at he
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he X.card

lemma density_bound {g m : ℂ} {A gbar c K : ℝ}
    (hc : InCouplingRange A gbar (1/6) g m) (ha : 0 < A)
    (hg : 0 < gbar) (hg' : gbar ≤ 1) (hk : |c| ≤ K) :
    ‖densityZero g m c‖ ≤ (6*K^2 + A*K)*gbar := by
  have hk' := (abs_nonneg _).trans hk
  have h₁ : ‖g‖ ≤ 2*gbar := by
    have h := norm_le_norm_sub_add g (gbar:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg hg.le] at h
    linarith [hc.1]
  have h₂ : ‖m‖ ≤ A*gbar := hc.2.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_ge hg hg' (by norm_num : (1:ℝ) ≤ 2-1/6)).trans_eq
      (Real.rpow_one _)) ha.le)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
    (pow_le_pow_left₀ (abs_nonneg _) hk 2) (by positivity) (by positivity))
    (mul_le_mul h₂ hk (abs_nonneg _) (by positivity))).trans_eq (by ring)

lemma sum_cells (g m : ℂ) (c : ℝ) (φ : Field σ hσ X) :
    (∑ l ∈ X, if hl : l ∈ X then potential Set.univ g m c
      (restrictField (singleton_subset_iff.mpr hl) φ) else 0) = potential Set.univ g m c φ := by
  rw [← sum_attach]
  unfold potential
  refine sum_congr rfl fun l _ => ?_
  have hsingle : (univ : Finset (↥({l.val} : Finset Blk))) = {⟨l.val, mem_singleton_self _⟩} := by
    ext x; simp [Subtype.ext_iff,mem_singleton.mp x.property]
  simp only [dif_pos l.property,hsingle,sum_singleton,Set.univ_inter]
  apply setIntegral_congr_fun (cb_meas _)
  intro r hr
  dsimp only
  rw [trace_restrictField (singleton_subset_iff.mpr l.property) φ
    ⟨_,mem_singleton_self l.val⟩ (zeroIndex 2) (cb_sub_cube hr)]

end
end ConformalPhi4.BMS.Projection
