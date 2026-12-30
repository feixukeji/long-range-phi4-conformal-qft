import ConformalQFT.ShellDecay
import ConformalQFT.ShellContinuum
import ConformalQFT.ShellAngle
import ConformalQFT.ShellRatio
import ConformalQFT.ShellErrorSlice

/-! Uniform approximation of the lattice shell throughout the Brillouin zone. -/

namespace ConformalQFT.Lattice.Shell
open Set MeasureTheory ConformalPhi4
open scoped SchwartzMap

/-- Use the quadratic ratio error on the continuum term. The ratio itself
is at most one, so it does not increase the error in the period sum. -/
lemma scaled_ratio_error (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ t > (0:ℝ),
      ratio s (t/ℓ) ∈ Ioc (0:ℝ) 1 ∧
      |ratio s (t/ℓ) - 1| * F (radial r t)^2 * ((1+r)^m * (1+t^2)) ≤ C * ℓ⁻¹^2 := by
  obtain ⟨C, hc, h⟩ := mass_ratio_error
  obtain ⟨D, hd, he⟩ := radial_sq_decay F m
  refine ⟨C*D, by positivity, fun s hs ℓ hℓ r hr t ht => ?_⟩
  obtain ⟨hρ, hb⟩ := h s hs (t/ℓ) (div_pos ht hℓ)
  refine ⟨hρ, ?_⟩
  have ha : |ratio s (t/ℓ) - 1| ≤ C * ℓ⁻¹^2 * (1+t^2) := by
    refine hb.trans ?_
    rw [div_eq_mul_inv, mul_pow, mul_left_comm C, mul_comm (t^2)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  calc
    _ ≤ C * ℓ⁻¹^2 * (1+t^2) * F (radial r t)^2 * ((1+r)^m * (1+t^2)) := by gcongr
    _ = C * ℓ⁻¹^2 * (F (radial r t)^2 * ((1+r)^m * (1+t^2)^2)) := by ring
    _ ≤ C * ℓ⁻¹^2 * D := mul_le_mul_of_nonneg_left (he r hr t ht.le) (by positivity)
    _ = _ := by ring

private lemma split_error {ρ u v : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 1) (hv : 0 ≤ v) :
    |ρ * u - v| ≤ |u - v| + |ρ - 1| * v := by
  rw [show ρ * u - v = ρ * (u - v) + (ρ - 1) * v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hρ.1, abs_of_nonneg hv]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hρ.2) _

/-- Pointwise comparison before multiplying by `flat s t`. The remaining
`(1+t²)⁻¹` integrates to one against this density. -/
lemma scaled_integrand_error (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone, ∀ t > (0:ℝ),
      |ratio s (t/ℓ) * slice F ℓ (symbol p) (t/ℓ) - F (radial (ℓ*‖p‖) t)^2| *
        ((1+ℓ*‖p‖)^m * (1+t^2)) ≤ C * ℓ⁻¹^2 := by
  obtain ⟨C, hc, h⟩ := scaled_slice_error F m
  obtain ⟨D, hd, he⟩ := scaled_ratio_error F m
  refine ⟨C+D, by positivity, fun s hs ℓ hℓ p hp t ht => ?_⟩
  have hl := zero_lt_one.trans_le hℓ
  obtain ⟨hρ, hb⟩ := he s hs ℓ hl (ℓ*‖p‖) (by positivity) t ht
  refine (mul_le_mul_of_nonneg_right (split_error hρ (sq_nonneg _)) (by positivity)).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (h ℓ hℓ p hp t ht.le) hb

/-- Equation (brill), with scaled momentum `P = ℓ • p`. -/
theorem brill (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone,
      |(ℓ^(2*s))⁻¹ * multiplier F s ℓ p - profile F s (ℓ*‖p‖)| * (1 + ℓ*‖p‖)^m ≤ C * ℓ⁻¹^2 := by
  obtain ⟨C, hc, h⟩ := scaled_integrand_error F m
  refine ⟨C, hc, fun s hs ℓ hℓ p hp => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hl := zero_lt_one.trans_le hℓ
  let g (t : ℝ) := ratio s (t/ℓ) * slice F ℓ (symbol p) (t/ℓ) - F (radial (ℓ*‖p‖) t)^2
  have hm : Measurable g := by
    have hu : Measurable (fun t => slice F ℓ (symbol p) (t/ℓ)) := by
      refine Measurable.tsum fun j => ?_
      exact (F.continuous.measurable.comp
        (show Measurable (fun t => ℓ * radius (symbol p) (t/ℓ) j) by
          unfold radius; fun_prop)).pow_const 2
    unfold g ratio mass radial
    fun_prop
  obtain ⟨hi, hb⟩ := flat_weight_bound hs' (by positivity : 0 < (1+ℓ*‖p‖)^m)
    hm (h s hs ℓ hℓ p hp)
  have hf := profile_integrand_integrable F hs' (by positivity : 0 ≤ ℓ*‖p‖)
  have he : (∫ t in Ioi (0:ℝ), flat s t * g t) =
      (ℓ^(2*s))⁻¹ * multiplier F s ℓ p - profile F s (ℓ*‖p‖) := by
    rw [multiplier, band_scaled F s _ hl, profile, eq_sub_iff_add_eq, ← integral_add hi hf]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [g, ← mul_add, sub_add_cancel]
  rw [← he]
  exact hb

end ConformalQFT.Lattice.Shell
