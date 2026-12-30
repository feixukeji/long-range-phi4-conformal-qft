import ConformalPhi4.Cov141
import ConformalQFT.ShellShort
import Mathlib.Analysis.Fourier.Inversion

/-! Long lengths are absolutely integrable in frequency space, including
the integration over the scale. Inversion gives the low frequency part
in the convention used by the continuum construction. -/
namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4 Filter Topology
open scoped Real FourierTransform SchwartzMap InnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 1300000

def waveBand (s : ℝ) (u : 𝓢(R3,ℝ)) (r : ℝ) (p : R3) :=
  (↑(r^(2*s-1) : ℝ) : ℂ) * 𝓕 (toC u) (r • p)

def longSpectrum (s : ℝ) (u : 𝓢(R3,ℝ)) (p : R3) :=
  ∫ r in Ioi (1:ℝ), waveBand s u r p

variable {s : ℝ}

lemma long_joint (hs : s ∈ Icc (3/4:ℝ) (4/5)) (u : 𝓢(R3,ℝ)) :
    Integrable (Function.uncurry (waveBand s u)) ((volume.restrict (Ioi 1)).prod volume) := by
  let V := 𝓕 (toC u)
  have hm : Measurable (Function.uncurry (waveBand s u)) := by
    unfold Function.uncurry waveBand
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      ((V.integrable (μ := volume)).comp_smul (zero_lt_one.trans hr).ne').const_mul
        (↑(r^(2*s-1):ℝ) : ℂ)
  have hi : IntegrableOn (fun r : ℝ => r^(2*s-4)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hs.2]) one_pos
  refine (Integrable.mul_const hi (∫ p, ‖V p‖)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  have hp := zero_lt_one.trans (show 1 < r from hr)
  simp only [Function.uncurry,waveBand,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun p => ‖V p‖) r (hR := hp.le),
    show Module.finrank ℝ R3 = 3 by simp [R3],smul_eq_mul,← mul_assoc,
    ← div_eq_mul_inv,← Real.rpow_natCast r 3,← Real.rpow_sub hp]
  push_cast
  rw [show 2*s-1-3 = 2*s-4 by ring]

lemma long_integrable (hs : s ∈ Icc (3/4:ℝ) (4/5)) (u : 𝓢(R3,ℝ)) :
    Integrable (longSpectrum s u) := (long_joint hs u).integral_prod_right

private lemma invert_band (s : ℝ) (u : 𝓢(R3,ℝ)) (x : R3) {r : ℝ} (hr : 0 < r) :
    𝓕⁻ (waveBand s u r) x = (↑(r^(2*s-4) * u (r⁻¹ • x)) : ℂ) := by
  let V := 𝓕 (toC u)
  let f (p : R3) := Complex.exp (↑(2*π*⟪p,r⁻¹ • x⟫_ℝ) * Complex.I) * V p
  have h : (∫ p, f p) = (u (r⁻¹ • x) : ℂ) := by
    calc
      _ = 𝓕⁻ V (r⁻¹ • x) := by rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']; rfl
      _ = _ := by rw [show 𝓕⁻ V = toC u from FourierTransform.fourierInv_fourier_eq _]; rfl
  have he (p : R3) : Complex.exp (↑(2*π*⟪p,x⟫_ℝ) * Complex.I) • waveBand s u r p =
      (↑(r^(2*s-1):ℝ) : ℂ) * f (r • p) := by
    unfold f waveBand V
    rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hr.ne',
      smul_eq_mul,mul_left_comm]
  rw [Real.fourierInv_eq']
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
    show Module.finrank ℝ R3 = 3 by simp [R3],Complex.real_smul,h,← mul_assoc,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← div_eq_mul_inv,← Real.rpow_natCast r 3,
    ← Real.rpow_sub hr]
  push_cast
  rw [show 2*s-1-3 = 2*s-4 by ring]

lemma length_inversion (s : ℝ) (u : R3 → ℝ) (x : R3) :
    (∫ r in Ioi (1:ℝ), r^(2*s-4) * u (r⁻¹ • x)) = Cov141.PU (3-2*s) u 0 1 x := by
  have hi : (fun t : ℝ => t⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [image_inv_eq_inv,inv_Ioi₀ zero_lt_one,inv_one]
  have hd (r : ℝ) (hr : r ∈ Ioi (1:ℝ)) :
      HasDerivWithinAt (fun t => t⁻¹) (-(r^2)⁻¹) (Ioi 1) r :=
    (hasDerivAt_inv (zero_lt_one.trans hr).ne').hasDerivWithinAt
  rw [Cov141.PU,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inv_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hp := zero_lt_one.trans (show 1 < r from hr)
  rw [smul_eq_mul,abs_neg,abs_of_pos (by positivity),Real.inv_rpow hp.le,
    ← Real.rpow_two r,← Real.rpow_neg hp.le,← Real.rpow_neg hp.le,
    ← mul_assoc,← Real.rpow_add hp,show -(2:ℝ) + -(3-2*s-1) = 2*s-4 by ring]

theorem invert_long (hs : s ∈ Icc (3/4:ℝ) (4/5)) (u : 𝓢(R3,ℝ)) (x : R3) :
    𝓕⁻ (longSpectrum s u) x = (Cov141.PU (3-2*s) u 0 1 x : ℂ) := by
  let e (p : R3) := Complex.exp (↑(2*π*⟪p,x⟫_ℝ) * Complex.I)
  let f (r : ℝ) (p : R3) := e p * waveBand s u r p
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioi 1)).prod volume) :=
    (long_joint hs u).bdd_mul (show Continuous (fun z : ℝ × R3 => e z.2) by
      unfold e; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  calc
    _ = ∫ p, ∫ r in Ioi (1:ℝ), f r p := by
      rw [Real.fourierInv_eq']
      simp only [longSpectrum,f,e,smul_eq_mul,integral_const_mul]
    _ = ∫ r in Ioi (1:ℝ), ∫ p, f r p := (integral_integral_swap (f := f) hi).symm
    _ = _ := by
      rw [← length_inversion,← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have h := invert_band s u x (zero_lt_one.trans hr)
      rw [Real.fourierInv_eq'] at h
      exact h

end
end ConformalQFT.Lattice.Shell
