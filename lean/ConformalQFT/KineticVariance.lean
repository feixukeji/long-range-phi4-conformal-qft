import ConformalQFT.KineticZone
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform bounds for the diagonal kinetic energy and the critical variance.
The integrable majorant is a multiple of the inverse square of the radius. -/

namespace ConformalQFT.Lattice

open ConformalPhi4 MeasureTheory Set
open scoped Real

noncomputable section

lemma symbol_lower {p : R3} (hp : p ∈ zone) : 4 / π^2 * ‖p‖^2 ≤ symbol p := by
  rw [symbol, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  linear_combination 2 * Real.cos_le_one_sub_mul_cos_sq (hp i)

lemma symbol_power_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun p => (symbol p)^s) zone :=
  (symbol_continuous.rpow_const (fun _ => Or.inr hs.le)).continuousOn.integrableOn_compact
    zone_compact

private lemma power_bounds {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (p : R3) :
    symbol p / 12 ≤ (symbol p)^s ∧ (symbol p)^s ≤ 12 := by
  obtain ⟨h₀, h₁⟩ := symbol_bounds p
  rcases le_total (symbol p) 1 with h | h
  · constructor
    · exact le_trans (by linarith) (Real.self_le_rpow_of_le_one h₀ h hs.2.le)
    · exact le_trans (Real.rpow_le_one h₀ h hs.1.le) (by norm_num)
  · exact ⟨le_trans (by linarith) (Real.one_le_rpow h hs.1.le),
      (Real.rpow_le_self_of_one_le h hs.2.le).trans h₁⟩

private def majorant (p : R3) := (12 * (4 / π^2)⁻¹) * ‖p‖^(-(2:ℝ))

private lemma majorant_integrable : IntegrableOn majorant zone := by
  have hi : LocallyIntegrable majorant volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 12 * (4 / π^2)⁻¹) (α := 2)
      (by simp [R3]) (by norm_num [R3]) (ae_of_all _ fun p => ?_) ?_
    · unfold majorant
      rw [Real.norm_of_nonneg (by positivity)]
    · exact (show Measurable majorant by unfold majorant; fun_prop).aestronglyMeasurable
  exact hi.integrableOn_isCompact zone_compact

private lemma inverse_bounds {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {p : R3} (hp : p ∈ zone) :
    (1/144) * symbol p ≤ (symbol p)^(-s) ∧ (symbol p)^(-s) ≤ majorant p := by
  rw [Real.rpow_neg (symbol_bounds p).1]
  by_cases hz : p = 0
  · subst p
    simp [symbol, majorant, Real.zero_rpow hs.1.ne', Real.zero_rpow (by norm_num : -(2:ℝ) ≠ 0)]
  have hpos : 0 < 4 / π^2 * ‖p‖^2 := by positivity
  have hsym := hpos.trans_le (symbol_lower hp)
  obtain ⟨hl, hu⟩ := power_bounds hs p
  constructor
  · refine le_trans ?_ (inv_anti₀ (Real.rpow_pos_of_pos hsym _) hu)
    linarith [(symbol_bounds p).2]
  · have he : 0 < (4 / π^2 * ‖p‖^2) / 12 := by positivity
    refine (inv_anti₀ he ((div_le_div_of_nonneg_right (symbol_lower hp) (by norm_num)).trans hl)).trans_eq ?_
    rw [majorant, Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_div, div_eq_mul_inv, mul_inv]
    ring

private lemma average_lower {g : R3 → ℝ} {a : ℝ} (hi : IntegrableOn g zone)
    (h : ∀ p ∈ zone, a * symbol p ≤ g p) :
    a * 6 ≤ (∫ p in zone, g p) / (2 * π)^3 := by
  have hsym : IntegrableOn symbol zone :=
    symbol_continuous.continuousOn.integrableOn_compact zone_compact
  have hm := setIntegral_mono_on (Integrable.const_mul hsym a) hi zone_compact.measurableSet h
  rw [integral_const_mul, zone_integral_symbol, ← mul_assoc] at hm
  exact (le_div_iff₀ (by positivity)).mpr hm

theorem variance_bound : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioo (3/4:ℝ) 1,
    c ≤ kinetic s 0 ∧ IntegrableOn (fun p => (symbol p)^(-s)) zone ∧ variance s ∈ Set.Ioc 0 C := by
  let D := (∫ p in zone, majorant p) / (2 * π)^3
  refine ⟨1/2, by norm_num, |D| + 1, by positivity, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hi : IntegrableOn (fun p => (symbol p)^(-s)) zone := by
    have hm := symbol_continuous.measurable.pow_const (-s)
    refine Integrable.mono' majorant_integrable hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem zone_compact.measurableSet fun p hp => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (symbol_bounds p).1 _)]
    exact (inverse_bounds hs' hp).2
  refine ⟨?_, hi, ?_, ?_⟩
  · simp only [kinetic, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      Real.cos_zero, mul_one]
    refine le_trans (by norm_num : (1/2:ℝ) ≤ (1/12) * 6)
      (average_lower (symbol_power_integrable hs'.1) (fun p _ => ?_))
    linarith [(power_bounds hs' p).1]
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/144) * 6)
      (average_lower hi fun p hp => (inverse_bounds hs' hp).1)
  · have hm := setIntegral_mono_on hi majorant_integrable zone_compact.measurableSet
      (fun p hp => (inverse_bounds hs' hp).2)
    exact (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (2 * π)^3)).trans
      ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))

end
end ConformalQFT.Lattice
