import ConformalQFT.ShellInversion

/-! Short lengths in the physical covariance. Integrating the absolute value
in space first gains three powers of the length; the length integral at
the single spatial point zero need not be absolutely convergent. -/

namespace ConformalQFT.Lattice.Shell

open MeasureTheory Set ConformalPhi4
open scoped Real FourierTransform SchwartzMap InnerProductSpace

noncomputable def short (s : ℝ) (u : R3 → ℝ) (x : R3) :=
  ∫ r in Ioc (0:ℝ) 1, r^(2*s-4) * u (r⁻¹ • x)

private lemma short_power (s : ℝ) {r : ℝ} (hr : 0 < r) :
    r^(2*s-4) * r^3 = r^(2*s-1) := by
  rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

lemma short_joint_integrable {s : ℝ} (hs : s ∈ Icc (3/4:ℝ) (4/5)) (u : 𝓢(R3,ℝ)) :
    Integrable (fun z : ℝ × R3 => z.1^(2*s-4) * u (z.1⁻¹ • z.2))
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  have hm : Measurable (fun z : ℝ × R3 => z.1^(2*s-4) * u (z.1⁻¹ • z.2)) :=
    (measurable_fst.pow_const _).mul
      (u.continuous.measurable.comp (measurable_fst.inv.smul measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      ((u.integrable (μ := volume)).comp_smul (inv_ne_zero hr.1.ne')).const_mul (r^(2*s-4))
  · have hi : IntegrableOn (fun r : ℝ => r^(2*s-1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hs.1]))
    refine (Integrable.mul_const hi (∫ x, ‖u x‖)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le (2*s-4)),
      integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖u x‖) hr.1.le,
      show Module.finrank ℝ R3 = 3 by simp [R3], smul_eq_mul, ← mul_assoc, short_power s hr.1]

theorem short_integrable {s : ℝ} (hs : s ∈ Icc (3/4:ℝ) (4/5)) (u : 𝓢(R3,ℝ)) :
    Integrable (short s u) :=
  (short_joint_integrable hs u).integral_prod_right

private lemma short_length (s : ℝ) (u : 𝓢(R3,ℝ)) (p : R3) {r : ℝ} (hr : 0 < r) :
    (∫ x, Complex.exp (↑(-2 * π * ⟪x,p⟫_ℝ) * Complex.I) *
      (↑(r^(2*s-4) * u (r⁻¹ • x)) : ℂ)) =
      (↑(r^(2*s-1) : ℝ) : ℂ) * 𝓕 (toC u) (r • p) := by
  let A (y : R3) := Complex.exp (↑(-2 * π * ⟪y,r • p⟫_ℝ) * Complex.I) * (u y : ℂ)
  have he (x : R3) : Complex.exp (↑(-2 * π * ⟪x,p⟫_ℝ) * Complex.I) *
      (↑(r^(2*s-4) * u (r⁻¹ • x)) : ℂ) = ↑(r^(2*s-4) : ℝ) * A (r⁻¹ • x) := by
    unfold A
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hr.ne',
      Complex.ofReal_mul (r^(2*s-4)), mul_left_comm]
  have ha : 𝓕 (toC u) (r • p) = ∫ y, A y := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    rfl
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume A hr.le,
    show Module.finrank ℝ R3 = 3 by simp [R3], Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, short_power s hr, ha]

theorem short_transform {s : ℝ} (hs : s ∈ Icc (3/4:ℝ) (4/5)) (u : 𝓢(R3,ℝ)) (p : R3) :
    𝓕 (fun x => (short s u x : ℂ)) p =
      ∫ r in Ioc (0:ℝ) 1, (↑(r^(2*s-1) : ℝ) : ℂ) * 𝓕 (toC u) (r • p) := by
  let A (r : ℝ) (x : R3) := Complex.exp (↑(-2 * π * ⟪x,p⟫_ℝ) * Complex.I) *
    (↑(r^(2*s-4) * u (r⁻¹ • x)) : ℂ)
  have hi : Integrable (Function.uncurry A) ((volume.restrict (Ioc 0 1)).prod volume) := by
    have hc : Continuous (fun z : ℝ × R3 =>
        Complex.exp (↑(-2 * π * ⟪z.2,p⟫_ℝ) * Complex.I)) := by fun_prop
    exact ((short_joint_integrable hs u).ofReal (𝕜 := ℂ)).bdd_mul
      hc.aestronglyMeasurable (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  calc
    _ = ∫ x, ∫ r in Ioc (0:ℝ) 1, A r x := by
      rw [Real.fourier_eq']
      simp only [A, short, smul_eq_mul, integral_const_mul, integral_complex_ofReal]
    _ = ∫ r in Ioc (0:ℝ) 1, ∫ x, A r x := (integral_integral_swap (f := A) hi).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioc fun _ hr => short_length s u p hr.1

end ConformalQFT.Lattice.Shell
