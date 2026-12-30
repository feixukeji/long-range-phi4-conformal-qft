import ConformalQFT.TwistedVariance

/-! The nonconstant part of the source has a uniform cubic envelope
with a prefactor linear in its total variation. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Moving
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6100
set_option Elab.async false

variable {j : Sm → ℝ} {γ : Measure Sm} {D : Finset Blk} {M C R : ℝ}

def error (j : Sm → ℝ) := exponent j - 1

lemma Atomic.exponent_meas (h : Atomic D j M) : Measurable (exponent j) :=
  Complex.continuous_ofReal.measurable.comp h.meas.exp

lemma Atomic.error_meas (h : Atomic D j M) : Measurable (error j) :=
  h.exponent_meas.sub measurable_const

lemma error_norm (j : Sm → ℝ) (ζ : Sm) : ‖error j ζ‖ = |Real.exp (j ζ)-1| := by
  rw [error,Pi.sub_apply,Pi.one_apply,exponent,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

lemma exponential_moment (hg : HasGaussianLaw j γ) (hz : (∫ ζ, j ζ ∂γ) = 0) (t : ℝ) :
    Integrable (fun ζ => Real.exp (t*j ζ)) γ ∧
      (∫ ζ, Real.exp (t*j ζ) ∂γ) = Real.exp (Var[j;γ] * t^2/2) := by
  obtain ⟨hi,he⟩ := Source.factor_mean hg hz t
  have h (ζ) : Real.exp (t*j ζ) = Real.exp (Var[j;γ] * t^2/2) * Source.factor γ j t ζ := by
    rw [Source.factor,← Real.exp_add,add_comm,sub_add_cancel]
  simp_rw [h,integral_const_mul,he,mul_one]
  exact ⟨hi.const_mul _,trivial⟩

lemma exp_powers [IsProbabilityMeasure γ] (hg : HasGaussianLaw j γ)
    (hz : (∫ ζ, j ζ ∂γ) = 0) {f : Sm → ℂ} (hf : Measurable f)
    (h : ∀ ζ, ‖f ζ‖ ≤ 1 + Real.exp (j ζ)) :
    Volume.HasPowers γ (fun ζ => 1 + ‖f ζ‖) := by
  refine ⟨fun _ => by positivity,fun n => ?_⟩
  have hi : Integrable (fun ζ => Real.exp (j ζ)^n) γ := by
    simp_rw [← Real.exp_nat_mul]
    exact (exponential_moment hg hz _).1
  refine (((integrable_const (1:ℝ)).add hi).const_mul ((3:ℝ)^n)).mono'
    ((measurable_const.add hf.norm).pow_const _).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity),Pi.add_apply]
  rcases le_total (Real.exp (j ζ)) 1 with h'|h'
  · exact (pow_le_pow_left₀ (by positivity) (show 1 + ‖f ζ‖ ≤ 3 by linarith [h ζ]) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  refine (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖f ζ‖ ≤ 3 * Real.exp (j ζ) by linarith [h ζ]) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

lemma source_powers (hj : Atomic D j M) [IsProbabilityMeasure γ] (hg : HasGaussianLaw j γ)
    (hz : (∫ ζ, j ζ ∂γ) = 0) :
    Volume.HasPowers γ (fun ζ => 1 + ‖exponent j ζ‖) ∧
      Volume.HasPowers γ (fun ζ => 1 + ‖error j ζ‖) := by
  refine ⟨exp_powers hg hz hj.exponent_meas (fun ζ => ?_),exp_powers hg hz hj.error_meas (fun ζ => ?_)⟩
  · rw [exponent,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    exact le_add_of_nonneg_left zero_le_one
  rw [error_norm]
  exact (abs_sub _ _).trans (by rw [Real.abs_exp,abs_one,add_comm])

def expCost (C R : ℝ) := 2 * Real.exp (C*(3*(R+1))^2/2)

lemma expCost_pos (C R : ℝ) : 0 < expCost C R := by unfold expCost; positivity

lemma envelope_aux [IsProbabilityMeasure γ] (hj : Measurable j)
    (hg : HasGaussianLaw j γ) (hz : (∫ ζ, j ζ ∂γ) = 0)
    {t A : ℝ} (ha : 0 ≤ A) (hv : Var[j;γ]*(3*t)^2/2 ≤ A) :
    let r := fun ζ => max 1 (Real.exp (t * |j ζ|) / (2*Real.exp A))
    Volume.CubeBound γ r := by
  intro r
  let u := fun ζ => Real.exp ((3*t)*j ζ)
  let v := fun ζ => Real.exp ((-(3*t))*j ζ)
  let b := 2 * Real.exp A
  have hb : 1 ≤ b := by
    unfold b; linarith [Real.add_one_le_exp A]
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hu : Integrable u γ ∧ (∫ ζ, u ζ ∂γ) ≤ Real.exp A := by
    obtain ⟨hi,he⟩ := exponential_moment hg hz (3*t)
    exact ⟨hi,he.trans_le (Real.exp_le_exp.mpr hv)⟩
  have hw : Integrable v γ ∧ (∫ ζ, v ζ ∂γ) ≤ Real.exp A := by
    obtain ⟨hi,he⟩ := exponential_moment hg hz (-(3*t))
    rw [neg_sq] at he
    exact ⟨hi,he.trans_le (Real.exp_le_exp.mpr hv)⟩
  have h (ζ) : r ζ ^ 3 ≤ 1 + (u ζ+v ζ)/b := by
    have h₀ : 0 < u ζ+v ζ := add_pos (Real.exp_pos _) (Real.exp_pos _)
    change max 1 (Real.exp (t*|j ζ|)/b) ^ 3 ≤ _
    rcases le_total (Real.exp (t*|j ζ|)/b) 1 with he|he
    · rw [max_eq_left he,one_pow]; exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_right he,div_pow,← Real.exp_nat_mul,Nat.cast_ofNat,← mul_assoc]
    refine le_add_of_nonneg_of_le zero_le_one (div_le_div₀ h₀.le ?_ hbp (le_self_pow₀ hb (by decide)))
    rcases le_total 0 (j ζ) with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hx,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hi : Integrable (fun ζ => 1 + (u ζ+v ζ)/b) γ :=
    (integrable_const _).add ((hu.1.add hw.1).div_const _)
  have hm : Measurable r := measurable_const.max ((hj.abs.const_mul _).exp.div_const _)
  have ht' : Integrable (fun ζ => r ζ ^ 3) γ := hi.mono' (hm.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)]
      exact h ζ)
  refine ⟨fun _ => le_max_left ..,ht',(integral_mono ht' hi h).trans ?_⟩
  erw [integral_add (integrable_const _) ((hu.1.add hw.1).div_const _),integral_const,
    probReal_univ,one_smul,integral_div,integral_add hu.1 hw.1]
  have hsum : (∫ ζ, u ζ ∂γ) + (∫ ζ, v ζ ∂γ) ≤ b := by unfold b; linarith [hu.2,hw.2]
  linarith [div_le_one_of_le₀ hsum hbp.le]

lemma Atomic.zero (hj : Atomic D j 0) : j = 0 := by
  obtain ⟨I,_,x,w,_,hw,he⟩ := hj
  have hz (i : I) : w i = 0 := abs_nonpos_iff.mp ((single_le_sum
    (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hw)
  funext ζ
  simp [he,hz]

theorem source_envelope [IsProbabilityMeasure γ]
    (hj : Atomic D j M) (hg : HasGaussianLaw j γ) (hz : (∫ ζ, j ζ ∂γ) = 0)
    (hc : 0 ≤ C) (hm : M ≤ R) (hv : Var[j;γ] ≤ C*M^2) :
    ∃ r : Sm → ℝ, Volume.CubeBound γ r ∧
      (∀ ζ, ‖error j ζ‖ ≤ (expCost C R * M) * r ζ) ∧
      ∀ ζ, ‖exponent j ζ‖ ≤ expCost C R * r ζ := by
  let A := C*(3*(R+1))^2/2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 1 ≤ expCost C R := by
    change 1 ≤ 2 * Real.exp A
    linarith [Real.add_one_le_exp A]
  rcases hj.nonneg.eq_or_lt with h|hM
  · subst M
    rw [hj.zero]
    refine ⟨fun _ => 1,⟨fun _ => le_rfl,by simp,by norm_num⟩,?_,?_⟩
    · intro ζ; simp [error_norm]
    intro ζ
    simpa only [exponent,Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,norm_one,mul_one] using hb
  let t := (R+1)/M
  have hv' : Var[j;γ]*(3*t)^2/2 ≤ A :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) zero_le_two).trans_eq
      (by unfold A t; field_simp)
  let r := fun ζ => max 1 (Real.exp (t * |j ζ|) / expCost C R)
  have ht (ζ) : Real.exp (t * |j ζ|) ≤ expCost C R * r ζ :=
    (div_le_iff₀' (expCost_pos _ _)).mp (le_max_right ..)
  have ht' : 1/M + 1 ≤ t := by
    unfold t
    rw [add_div]
    linarith [(one_le_div hM).mpr hm]
  refine ⟨r,envelope_aux hj.meas hg hz ha hv',fun ζ => ?_,fun ζ => ?_⟩
  · rw [error_norm,mul_comm (expCost C R),mul_assoc]
    refine (End.exp_difference _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (ht ζ) hM.le))
    have hu : |j ζ| ≤ M * Real.exp (1/M * |j ζ|) := by
      rw [← div_le_iff₀' hM,one_div,← div_eq_inv_mul]
      linarith [Real.add_one_le_exp (|j ζ|/M)]
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add,← add_one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht' (abs_nonneg _))) hM.le
  rw [exponent,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  exact (Real.exp_le_exp.mpr ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _)
    ((le_add_of_nonneg_left (by positivity : 0 ≤ 1/M)).trans ht')))).trans (ht ζ)

end
end ConformalQFT.Lattice.Mesh.Quotient
