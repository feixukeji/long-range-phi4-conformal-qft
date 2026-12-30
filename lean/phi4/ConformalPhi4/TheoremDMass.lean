import ConformalPhi4.TheoremDShell

/-! Appendix A, C3. Uniform spatial mass of differentiated shells. -/

open MeasureTheory Set Filter
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section

variable (D : DCutoff) {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)

def massD (l : List (Fin 3)) := CD.n1 (pw l D.shell)

lemma massD_nonneg (l) : 0 ≤ D.massD l := CD.n1_nonneg _

theorem shell_mass_integral (hs₁ : s ≤ 1) (l : List (Fin 3)) :
    (∫ x, |(pw l (D.shellIntegral hp hs.le) : E3 → ℝ) x|) ≤
      (∫ r in s..1, r ^ (p + l.length - 4)) * D.massD l := by
  let k := fun r : ℝ => fun x : E3 =>
    r^(p-1) * r^l.length * (pw l D.shell : E3 → ℝ) (r • x)
  let b := p + l.length - 4
  have he (r : ℝ) (hr : 0 < r) : (∫ x, ‖k r x‖) = r^b * D.massD l := by
    have ht : 0 ≤ r^(p-1)*r^l.length := by positivity
    simp only [k,Real.norm_eq_abs,abs_mul (r^(p-1)*r^l.length),abs_of_nonneg ht]
    rw [integral_const_mul, Measure.integral_comp_smul volume
      (fun x => |(pw l D.shell : E3 → ℝ) x|) r,show Module.finrank ℝ E3 = 3 by simp,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)),smul_eq_mul,← mul_assoc]
    change _ = _ * ∫ x, |(pw l D.shell : E3 → ℝ) x|
    congr 1
    rw [← Real.rpow_natCast (x := r) (n := 3),← Real.rpow_neg hr.le,
      ← Real.rpow_natCast (x := r) (n := l.length),← Real.rpow_add hr,← Real.rpow_add hr]
    unfold b; push_cast; congr 1; ring
  have hm : Measurable (Function.uncurry k) :=
    ((measurable_fst.pow_const _).mul (measurable_fst.pow_const _)).mul
      ((sm_cont _).measurable.comp (measurable_fst.smul measurable_snd))
  have hi : Integrable (Function.uncurry k) ((volume.restrict (Ioc s 1)).prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (((sm_cont _).integrable_of_hasCompactSupport (μ := volume) (pw_cpt D.shell_compact l)).comp_smul
        (hs.trans hr.1).ne').const_mul (r^(p-1)*r^l.length)
    · have hb : ContinuousOn (fun r : ℝ => r^b) (Icc s 1) :=
        continuous_id.continuousOn.rpow_const fun _ hr => Or.inl (hs.trans_le hr.1).ne'
      refine (((hb.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Ioc_subset_Icc_self).mul_const (D.massD l)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (he r (hs.trans hr.1)).symm
  simp_rw [shell_deriv,← Real.norm_eq_abs]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hi.norm.integral_prod_right (Eventually.of_forall fun x =>
      norm_integral_le_integral_norm (fun r => k r x))).trans_eq ?_
  rw [← integral_integral_swap hi.norm, intervalIntegral.integral_of_le hs₁, ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => he r (hs.trans hr.1)

variable {L : ℝ} (hL : 1 ≤ L)

theorem shell_mass_D2 (hp₁ : 7/5 ≤ p) (hs₁ : s ≤ 1) (l : List (Fin 3)) (hl : 2 ≤ l.length) :
    (∫ x, |(pw l (D.shellIntegral hp hs.le) : E3 → ℝ) x|) ≤ 3 * D.massD l := by
  refine (D.shell_mass_integral hp hs hs₁ l).trans
    (mul_le_mul_of_nonneg_right ?_ (D.massD_nonneg l))
  have hb : -1 < p + (l.length:ℝ) - 4 := by linarith [(show (2:ℝ) ≤ l.length by exact_mod_cast hl)]
  rw [integral_rpow (Or.inl hb),Real.one_rpow,div_le_iff₀ (by linarith)]
  linarith [Real.rpow_nonneg hs.le (p + l.length - 4 + 1),
    (show (2:ℝ) ≤ l.length by exact_mod_cast hl)]

theorem shell_mass (hp₂ : p ≤ 3/2) :
    (∫ x, |(D.shellIntegral hp (inv_nonneg.mpr (zero_le_one.trans hL)) : E3 → ℝ) x|) ≤
      D.massD [] * L^(3-p) := by
  have hLp := zero_lt_one.trans_le hL
  have h := D.shell_mass_integral hp (inv_pos.mpr hLp) (inv_le_one_of_one_le₀ hL) []
  simp only [pw_nil,List.length_nil,Nat.cast_zero,add_zero] at h
  rw [mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (D.massD_nonneg []))
  have h0 : (0:ℝ) ∉ uIcc L⁻¹ 1 := by
    rw [uIcc_of_le (inv_le_one_of_one_le₀ hL)]
    exact fun hz => (inv_pos.mpr hLp).not_ge hz.1
  rw [integral_rpow (Or.inr ⟨by linarith,h0⟩), Real.one_rpow,Real.inv_rpow hLp.le,
    ← Real.rpow_neg hLp.le, show -(p-4+1) = 3-p by ring,
    div_le_iff_of_neg (by linarith)]
  nlinarith [Real.rpow_nonneg hLp.le (3-p)]

end
end ConformalPhi4.Flow.FC.DCutoff
