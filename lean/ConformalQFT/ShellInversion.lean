import ConformalQFT.ShellFourier
import ConformalQFT.ShellWeighted
import ConformalQFT.ShellShape

/-! Inverse Fourier transforms at one length, with the angular-frequency
normalization on the continuum and on the rescaled mesh. -/

namespace ConformalQFT.Lattice.Shell

open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap FourierTransform InnerProductSpace Real

private lemma integral_dilate (w : R3 → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ p : R3, w (r • p)) = (r^3)⁻¹ * ∫ p, w p := by
  rw [Measure.integral_comp_smul volume w r, show Module.finrank ℝ R3 = 3 by simp [R3],
    abs_of_pos (by positivity), smul_eq_mul]

/-- Take real parts in Fourier inversion before changing to angular units. -/
private lemma angular_inverse {u : 𝓢(R3,ℝ)} {w : R3 → ℝ}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (w p : ℂ)) (x : R3) :
    angular w x = u x := by
  let U := 𝓕 (toC u)
  let A (p : R3) := Complex.exp (↑(2 * π * ⟪p,x⟫_ℝ) * Complex.I)
  have hi : Integrable (fun p => A p * U p) :=
    U.integrable.bdd_mul (show Continuous A by unfold A; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  have he : (∫ p, A p * U p) = (u x : ℂ) := by
    change _ = toC u x
    calc
      _ = 𝓕⁻ U x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        rfl
      _ = _ := by rw [show 𝓕⁻ U = toC u from FourierTransform.fourierInv_fourier_eq _]
  have hw (p : R3) : U p = (w ((2*π) • p) : ℂ) := by
    simpa only [inv_smul_smul₀ (by positivity : (2:ℝ)*π ≠ 0)] using hu ((2*π) • p)
  have hr := integral_re hi
  rw [he, RCLike.re_to_complex, Complex.ofReal_re] at hr
  let W (p : R3) := w p * Real.cos ⟪p,x⟫_ℝ
  calc
    angular w x = ∫ p : R3, W ((2*π) • p) := by
      rw [integral_dilate W (by positivity : (0:ℝ) < 2*π), angular, div_eq_inv_mul]
    _ = u x := by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) hr
      simp only [W, A, hw, real_inner_smul_left, RCLike.re_to_complex, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_comm _ _

theorem angular_profile {F : 𝓢(ℝ,ℝ)} {u : 𝓢(R3,ℝ)} {s : ℝ}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*Real.pi)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    {r : ℝ} (hr : 0 < r) (x : R3) :
    angular (fun p : R3 => r^(2*s-1) * profile F s ‖r • p‖) x = r^(2*s-4) * u (r⁻¹ • x) := by
  let W (p : R3) := profile F s ‖p‖ * Real.cos ⟪p,r⁻¹ • x⟫_ℝ
  have he (p : R3) : r^(2*s-1) * profile F s ‖r • p‖ * Real.cos ⟪p,x⟫_ℝ =
      r^(2*s-1) * W (r • p) := by
    unfold W
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hr.ne', mul_assoc]
  have hu' : (∫ p, W p) / (2*π)^3 = u (r⁻¹ • x) :=
    angular_inverse (w := fun p => profile F s ‖p‖) hu _
  rw [angular, ← hu']
  simp_rw [he]
  rw [integral_const_mul, integral_dilate W hr,
    show 2*s-4 = (2*s-1) - (↑(3:ℕ):ℝ) by push_cast; ring,
    Real.rpow_sub_natCast hr.ne']
  ring

private lemma embedded_cos (p : R3) (z : Site) : Real.cos ⟪p, embed z⟫_ℝ = harmonic z p := by
  simp [PiLp.inner_apply, embed, harmonic, mul_comm]

theorem angular_scaledBand (F : 𝓢(ℝ,ℝ)) (s : ℝ) {r H : ℝ} (hr : 0 < r) (hH : 0 < H)
    (z : Site) :
    angular (fun p : R3 => r^(2*s-1) * scaledBand F s (H*r) (r • p)) (H⁻¹ • embed z) =
      H^(3-2*s) * (kernel F s (H*r) z / r) := by
  let W := zone.indicator (fun p => multiplier F s (H*r) p * harmonic z p)
  have he (p : R3) :
      r^(2*s-1) * scaledBand F s (H*r) (r • p) * Real.cos ⟪p,H⁻¹ • embed z⟫_ℝ =
      (r^(2*s-1) * ((H*r)^(2*s))⁻¹) * W (H⁻¹ • p) := by
    have heq : (H*r)⁻¹ • r • p = H⁻¹ • p := by
      rw [mul_inv, ← smul_smul, inv_smul_smul₀ hr.ne']
    rw [scaledBand, heq, real_inner_smul_right, ← real_inner_smul_left, embedded_cos]
    unfold W
    by_cases hp : H⁻¹ • p ∈ zone
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      ring
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero, zero_mul, mul_zero]
  have hi : (∫ p, W p) / (2*π)^3 = kernel F s (H*r) z := by
    rw [kernel, fourier, ← integral_indicator zone_compact.measurableSet]
  rw [angular, ← hi]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume W hH.le,
    show Module.finrank ℝ R3 = 3 by simp [R3], smul_eq_mul,
    Real.rpow_sub_one hr.ne', Real.mul_rpow hH.le hr.le, Real.rpow_sub hH, Real.rpow_ofNat]
  have hn := (Real.rpow_pos_of_pos hr (2*s)).ne'
  field_simp

end ConformalQFT.Lattice.Shell
