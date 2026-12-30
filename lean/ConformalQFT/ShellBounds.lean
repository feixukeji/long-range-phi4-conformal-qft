import ConformalQFT.ShellCovariance
import ConformalQFT.ShellDecay
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Frequency moments and the uniform spatial bound for a single lattice shell. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap

private noncomputable def weight (p : R3) := (1 + ‖p‖)^(-(4:ℝ))

private lemma weight_int : Integrable weight :=
  integrable_one_add_norm (by norm_num [R3])

private lemma weighted_le {w A ℓ : ℝ} {n : ℕ} {p : R3}
    (hw : 0 ≤ w) (hl : 0 < ℓ) (h : w * (1 + ℓ * ‖p‖)^(n+4) ≤ A) :
    w * ‖p‖^n ≤ A / ℓ^n * weight (ℓ • p) := by
  rw [weight, norm_smul_of_nonneg hl.le, Real.rpow_neg (by positivity), Real.rpow_ofNat,
    ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  calc
    _ = w * ((ℓ * ‖p‖)^n * (1 + ℓ * ‖p‖)^4) := by rw [mul_pow]; ring
    _ ≤ w * ((1 + ℓ * ‖p‖)^n * (1 + ℓ * ‖p‖)^4) := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ ≤ A := by rw [← pow_add]; exact h

/-- The extra four decay powers yield an integrable majorant after `P = ℓ • p`.
The Jacobian contributes three powers of the scale and the weight contributes `n`. -/
theorem spectral_moments (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ),
      IntegrableOn (fun p => multiplier F s ℓ p * ‖p‖^n) zone ∧
      (∫ p in zone, multiplier F s ℓ p * ‖p‖^n) ≤ C * ℓ^(2*s-3-(n:ℝ)) := by
  obtain ⟨A,hA,hdec⟩ := multiplier_decay F (n+4)
  have hw (p : R3) : 0 ≤ weight p := by unfold weight; positivity
  have hI : 0 ≤ ∫ p, weight p := integral_nonneg hw
  refine ⟨A * (∫ p, weight p) + 1, by positivity, fun s hs ℓ hℓ => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hl := zero_lt_one.trans_le hℓ
  have hm : Measurable (multiplier F s ℓ) :=
    (measurable_frequency F.continuous.measurable s).comp measurable_prodMk_left
  let B := A * ℓ^(2*s) / ℓ^n
  have hB : 0 ≤ B := by unfold B; positivity
  have hi : Integrable (fun p => B * weight (ℓ • p)) := (weight_int.comp_smul hl.ne').const_mul B
  have hle : ∀ᵐ p ∂volume.restrict zone,
      ‖multiplier F s ℓ p * ‖p‖^n‖ ≤ B * weight (ℓ • p) := by
    filter_upwards [ae_restrict_mem zone_compact.measurableSet] with p hp
    have hnn : 0 ≤ multiplier F s ℓ p := band_nonneg hs' F ℓ _
    rw [Real.norm_of_nonneg (mul_nonneg hnn (by positivity))]
    exact weighted_le hnn hl (hdec s hs ℓ hℓ p hp)
  have hint : IntegrableOn (fun p => multiplier F s ℓ p * ‖p‖^n) zone :=
    hi.integrableOn.mono' (hm.mul (measurable_norm.pow_const n)).aestronglyMeasurable hle
  refine ⟨hint, (integral_mono_ae hint hi.integrableOn
    (hle.mono fun p hp => (le_abs_self _).trans hp)).trans ?_⟩
  refine (setIntegral_le_integral hi (ae_of_all _ fun p => mul_nonneg hB (hw _))).trans ?_
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume weight ℓ (hR := hl.le),
    show Module.finrank ℝ R3 = 3 by simp [R3], smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hl.le (2*s-3-(n:ℝ))))
  unfold B
  rw [Real.rpow_sub hl, Real.rpow_sub hl, Real.rpow_natCast, Real.rpow_ofNat]
  exact le_of_eq (by ring)

theorem kernel_bound (F : 𝓢(ℝ,ℝ)) : ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5),
    ∀ ℓ ≥ (1:ℝ), ∀ z : Site, |kernel F s ℓ z| ≤ C * ℓ^(2*s-3) := by
  obtain ⟨C,hC,h⟩ := spectral_moments F 0
  refine ⟨C / (2 * Real.pi)^3, by positivity, fun s hs ℓ hℓ z => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hi := h s hs ℓ hℓ
  simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero] at hi
  rw [kernel, fourier, abs_div, abs_of_pos (by positivity : 0 < (2 * Real.pi)^3),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hi.2) (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi.1 (ae_of_all _ fun p => ?_)
  have hnn : 0 ≤ multiplier F s ℓ p := band_nonneg hs' F ℓ _
  rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
  exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)

end ConformalQFT.Lattice.Shell
