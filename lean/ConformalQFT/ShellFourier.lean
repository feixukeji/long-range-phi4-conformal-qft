import ConformalQFT.ShellCovariance
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Fourier extensions in angular frequency units. The constants in
the derivative bounds depend only on the order. -/
open MeasureTheory Set Filter Topology VectorFourier
open scoped FourierTransform Real InnerProductSpace ContDiff
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000

def angular (w : R3 → ℝ) (x : R3) :=
  (∫ p, w p * Real.cos ⟪p,x⟫_ℝ) / (2*π)^3

private def pairing : R3 →L[ℝ] R3 →L[ℝ] ℝ := (2*π)⁻¹ • innerSL ℝ
private def readout : ℂ →L[ℝ] ℝ := ((2*π)^3)⁻¹ • Complex.reCLM
private def transform (w : R3 → ℝ) :=
  fourierIntegral Real.fourierChar volume pairing.toLinearMap₁₂ (fun p => (w p : ℂ))

lemma angular_sub {u v : R3 → ℝ} (hu : Integrable u) (hv : Integrable v) :
    angular (u-v) = angular u - angular v := by
  funext x
  have hh {w : R3 → ℝ} (hw : Integrable w) : Integrable (fun p => w p * Real.cos ⟪p,x⟫_ℝ) :=
    hw.mul_bdd (show Continuous (fun p => Real.cos ⟪p,x⟫_ℝ) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  simp only [angular,Pi.sub_apply,sub_mul,integral_sub (hh hu) (hh hv),sub_div]

private lemma angular_read {w : R3 → ℝ} (hw : Integrable w) :
    angular w = readout ∘ transform w := by
  funext x
  have hi := (Real.fourierIntegral_convergent_iff' (μ := volume)
    (f := fun p => (w p : ℂ)) pairing x).mpr hw.ofReal
  change _ = ((2*π)^3)⁻¹ * (transform w x).re
  have he := integral_re hi
  change _ = (transform w x).re at he
  rw [angular,← he,div_eq_inv_mul]
  refine congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun p => ?_))
  have he : 2*π*(-pairing p x) = -⟪p,x⟫_ℝ := by
    change 2*π*(-((2*π)⁻¹ * ⟪p,x⟫_ℝ)) = _
    rw [mul_neg,mul_inv_cancel_left₀ (by positivity)]
  simp only [Circle.smul_def,Real.fourierChar_apply,he,RCLike.re_to_complex,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  exact mul_comm ..

variable {w : R3 → ℝ}

private lemma complex_weight
    (hi : ∀ n : ℕ, Integrable (fun p => |w p| * ‖p‖^n)) (n : ℕ) :
    Integrable (fun p => ‖p‖^n * ‖(w p:ℂ)‖) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,mul_comm] using hi n

lemma integrable_of_moments (hm : Measurable w)
    (hi : ∀ n : ℕ, Integrable (fun p => |w p| * ‖p‖^n)) : Integrable w :=
  (hi 0).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by simp [Real.norm_eq_abs])

private lemma smooth_transform (hi : ∀ n : ℕ, Integrable (fun p => |w p| * ‖p‖^n)) :
    ContDiff ℝ ∞ (transform w) :=
  contDiff_fourierIntegral (N := ⊤) pairing (fun n _ => complex_weight hi n)

theorem smooth_angular (hm : Measurable w) (hi : ∀ n : ℕ, Integrable (fun p => |w p| * ‖p‖^n)) :
    ContDiff ℝ ∞ (angular w) := by
  rw [angular_read (integrable_of_moments hm hi)]
  exact readout.contDiff.comp (smooth_transform hi)

def derivativeCost (n : ℕ) := ‖readout‖ * (2 * π * ‖pairing‖)^n

lemma derivativeCost_nonneg (n : ℕ) : 0 ≤ derivativeCost n := by
  unfold derivativeCost; positivity

theorem angular_bound (hm : Measurable w) (hi : ∀ n : ℕ, Integrable (fun p => |w p| * ‖p‖^n))
    (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ n (angular w) x‖ ≤ derivativeCost n * ∫ p, |w p| * ‖p‖^n := by
  have hw := integrable_of_moments hm hi
  rw [angular_read hw,derivativeCost,mul_assoc]
  refine (readout.norm_iteratedFDeriv_comp_left
    (smooth_transform hi).contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  unfold transform
  rw [iteratedFDeriv_fourierIntegral (N := ⊤) pairing
    (fun n _ => complex_weight hi n) hw.ofReal.1 (le_top : (n:ℕ∞) ≤ ⊤)]
  refine (norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _)
    ((hi n).const_mul _) (ae_of_all _ fun p => ?_)
  refine (norm_fourierPowSMulRight_le _ _ _ _).trans_eq ?_
  simp only [Complex.norm_real,Real.norm_eq_abs]
  ring

end
end ConformalQFT.Lattice.Shell
