import ConformalQFT.ShellMass
import ConformalQFT.ShellDecaySlice

/-! Integrability on the full spectral band and rapid decay of the lattice
shell multiplier, uniformly over the Stieltjes exponents `0 < s < 1`. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap

/-- Keep the scale dependence of the period sum explicit, so that the same
bound also applies to shells of length less than one. -/
lemma weighted_band_majorant (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) 1, ∀ ℓ > (0:ℝ), ∀ η > (0:ℝ), ∀ x : ℝ,
      ∀ v ≥ (0:ℝ), (∀ j, v ≤ 2 * |freq x j|) →
      ‖density s η * ℓ^2 * slice F ℓ x η * (1+ℓ*v)^m‖ ≤
        C * (∑' j, periodWeight ℓ j) * decayWeight s ℓ η := by
  obtain ⟨C, hc, h⟩ := slice_decay F m
  refine ⟨C, hc, fun s hs ℓ hℓ η hη x v hv he => ?_⟩
  have hd := density_pos hs hη
  have hf : 0 ≤ slice F ℓ x η := tsum_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg (by positivity), mul_assoc (density s η * ℓ^2)]
  refine (mul_le_mul_of_nonneg_left (h ℓ hℓ x η v hv he) (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_comm (density s η * ℓ^2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (density_le_decayWeight hs hℓ hη)
    (mul_pos hc (periodWeight_sum_pos hℓ)).le

theorem band_majorant (F : 𝓢(ℝ,ℝ)) {s ℓ : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) :
    ∃ W : ℝ → ℝ, IntegrableOn W (Ioi 0) ∧ ∀ η > 0, ∀ x ∈ Icc (0:ℝ) 12,
      ‖density s η * ℓ^2 * slice F ℓ x η‖ ≤ W η := by
  obtain ⟨C, -, h⟩ := weighted_band_majorant F 0
  refine ⟨fun η => C * (∑' j, periodWeight ℓ j) * decayWeight s ℓ η,
    Integrable.const_mul (decayWeight_integral hs hℓ).1 _, fun η hη x _ => ?_⟩
  simpa only [pow_zero, mul_one] using h s hs ℓ hℓ η hη x 0 le_rfl (fun _ => by positivity)

lemma band_integrand_integrable (F : 𝓢(ℝ,ℝ)) {s ℓ x : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) (hx : x ∈ Icc (0:ℝ) 12) :
    IntegrableOn (fun η => density s η * ℓ^2 * slice F ℓ x η) (Ioi 0) := by
  obtain ⟨W, hi, h⟩ := band_majorant F hs hℓ
  have hd : Measurable (density s) := by unfold density mass; fun_prop
  have hf : Measurable (slice F ℓ x) := by
    refine Measurable.tsum fun j => ?_
    exact (F.continuous.measurable.comp
      (show Measurable (fun η => ℓ * radius x η j) by unfold radius; fun_prop)).pow_const 2
  exact Integrable.mono' hi ((hd.mul_const _).mul hf).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => h η hη x hx)

/-- Integrating the majorant gives the factor `ℓ^(2*s)` exactly. The
remaining sum is bounded by its value at `ℓ = 1`, independently of `s`. -/
theorem multiplier_decay_Ioo (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) 1, ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone,
      multiplier F s ℓ p * (1 + ℓ*‖p‖)^m ≤ C * ℓ^(2*s) := by
  obtain ⟨C, hc, h⟩ := weighted_band_majorant F m
  refine ⟨C * (∑' j, periodWeight 1 j), mul_pos hc (periodWeight_sum_pos one_pos),
    fun s hs ℓ hℓ p hp => ?_⟩
  have hℓ' := zero_lt_one.trans_le hℓ
  obtain ⟨hi, he⟩ := decayWeight_integral hs hℓ'
  have hf := band_integrand_integrable F hs hℓ' (symbol_bounds p)
  rw [multiplier, band, ← integral_mul_const]
  calc
    _ ≤ ∫ η in Ioi (0:ℝ), C * (∑' j, periodWeight ℓ j) * decayWeight s ℓ η := by
      refine integral_mono_ae (Integrable.mul_const hf _) (Integrable.const_mul hi _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => ?_)
      exact (le_abs_self _).trans (h s hs ℓ hℓ' η hη (symbol p) ‖p‖
        (norm_nonneg _) (norm_le_two_freq hp))
    _ ≤ _ := by
      rw [integral_const_mul, he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (periodWeight_sum_le hℓ) hc.le)
        (Real.rpow_nonneg hℓ'.le _)

theorem multiplier_decay (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone,
      multiplier F s ℓ p * (1 + ℓ*‖p‖)^m ≤ C * ℓ^(2*s) := by
  obtain ⟨C, hc, h⟩ := multiplier_decay_Ioo F m
  exact ⟨C, hc, fun s hs => h s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

end ConformalQFT.Lattice.Shell
