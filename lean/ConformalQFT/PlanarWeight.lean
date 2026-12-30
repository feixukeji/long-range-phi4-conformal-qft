import ConformalQFT.Increment
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Planar smearing and summability of its Fourier weights on the shifted lattice. -/

namespace ConformalQFT.Twist

open ConformalPhi4 MeasureTheory
open scoped InnerProductSpace SchwartzMap FourierTransform

abbrev R2 := EuclideanSpace ℝ (Fin 2)

noncomputable def spatialFreq (T : ℝ) (m : Index) : R2 := !₂[p T m, q T m]

/-- Mathlib uses the Fourier phase `-2πi⟪x,ξ⟫`, so the physical momentum
is divided by `2π` at the sampling point. -/
noncomputable def weight (T : ℝ) (f : 𝓢(R2,ℝ)) (m : Index) : ℝ :=
  ‖𝓕 (toC f) ((2*Real.pi)⁻¹ • spatialFreq T m)‖^2

theorem weight_pos (T : ℝ) (f : 𝓢(R2,ℝ)) (m : Index) : 0 ≤ weight T f m := sq_nonneg _

private lemma sample_coords {T : ℝ} (hT : 0 < T) (m : Index) :
    let ξ := (2 * Real.pi)⁻¹ • spatialFreq T m
    (m.1 : ℝ) + 1/2 = T * ξ 0 ∧ (m.2 : ℝ) + 0 = T * ξ 1 := by
  have h (z : ℝ) : z = T * ((2 * Real.pi)⁻¹ * (2 * Real.pi * z / T)) := by
    rw [← mul_div_assoc, inv_mul_cancel_left₀ (by positivity), mul_div_cancel₀ _ hT.ne']
  refine ⟨h _, ?_⟩
  rw [add_zero]
  exact h _

/-- Each coordinate of the lattice costs at most two powers in a Schwartz
seminorm, uniformly for shifts of size at most one half. -/
private lemma sample_bound (g : 𝓢(R2,ℂ)) (T : ℝ) (ξ : R2) (i : Fin 2) {z c : ℝ}
    (hz : z + c = T * ξ i) (hc : c^2 ≤ 1/2) :
    (z^2 + 1) * ‖g ξ‖ ≤ 2 * T^2 * SchwartzMap.seminorm ℝ 2 0 g +
      2 * SchwartzMap.seminorm ℝ 0 0 g := by
  have hi : (z + c)^2 ≤ T^2 * ‖ξ‖^2 := by
    rw [hz, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg ξ)]
    exact PiLp.norm_apply_le ξ i
  calc
    _ ≤ (2 * T^2 * ‖ξ‖^2 + 2) * ‖g ξ‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [sq_nonneg (z + 2 * c)]
    _ = 2 * T^2 * (‖ξ‖^2 * ‖g ξ‖) + 2 * ‖g ξ‖ := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 ξ) (by positivity))
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ g ξ) (by norm_num))

theorem weight_sum {T : ℝ} (hT : 0 < T) (f : 𝓢(R2,ℝ)) : Summable (weight T f) := by
  have h₁ : Summable (fun k : ℤ => ((k:ℝ)^2 + 1)⁻¹) := by
    have he (k : ℤ) : Circle.freq (2 * Real.pi) k = k := by
      rw [Circle.freq, mul_div_cancel_left₀ _ (by positivity)]
    simpa only [he, Real.rpow_neg_one] using Circle.summable_of_half_lt
      (show (1:ℝ)/2 < 1 by norm_num) (show 0 < 2 * Real.pi by positivity) zero_lt_one
  have h₂ := h₁.mul_of_nonneg h₁ (fun k => by dsimp; positivity) (fun k => by dsimp; positivity)
  let g : 𝓢(R2,ℂ) := 𝓕 (toC f)
  let C := 2 * T^2 * SchwartzMap.seminorm ℝ 2 0 g + 2 * SchwartzMap.seminorm ℝ 0 0 g
  refine Summable.of_nonneg_of_le (weight_pos T f) (fun m => ?_) (h₂.mul_left (C^2))
  let ξ := (2 * Real.pi)⁻¹ • spatialFreq T m
  obtain ⟨hx, hy⟩ := sample_coords hT m
  have h₀ := sample_bound g T ξ 0 hx (by norm_num)
  have h₁' := sample_bound g T ξ 1 hy (by norm_num)
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖g ξ‖^2 * (((m.1:ℝ)^2 + 1) * ((m.2:ℝ)^2 + 1)) ≤ C^2
  rw [sq C]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₀ h₁' (by positivity) (le_trans (by positivity) h₀))
  ring

theorem exists_planar : ∃ f : 𝓢(R2,ℝ), (∀ x, 0 ≤ f x) ∧
    (∀ A : R2 ≃ₗᵢ[ℝ] R2, ∀ x, f (A x) = f x) ∧ (∀ x, 1/16 ≤ ‖x‖ → f x = 0) ∧
    (∫ x, f x) = 1 := by
  let g : R2 → ℝ := fun x => Real.smoothTransition (1 - 256 * ‖x‖^2)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hzero (x : R2) (hx : 1/16 ≤ ‖x‖) : g x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [sq_nonneg (‖x‖ - 1/16)]
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:R2) (1/16)) fun x hx => hzero x ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hn (x : R2) : 0 ≤ g x := Real.smoothTransition.nonneg _
  have h₀ : g 0 = 1 := Real.smoothTransition.one_of_one_le (by simp)
  have hp : 0 < ∫ x, g x := integral_pos_of_integrable_nonneg_nonzero hg.continuous
    (hg.continuous.integrable_of_hasCompactSupport hc) hn (by rw [h₀]; exact one_ne_zero)
  refine ⟨(∫ x, g x)⁻¹ • hc.toSchwartzMap hg, ?_, ?_, ?_, ?_⟩
  · exact fun x => mul_nonneg (inv_pos.mpr hp).le (hn x)
  · intro A x
    change (∫ y, g y)⁻¹ * g (A x) = (∫ y, g y)⁻¹ * g x
    simp only [g, A.norm_map]
  · intro x hx
    change (∫ y, g y)⁻¹ * g x = 0
    rw [hzero x hx, mul_zero]
  · change (∫ x, (∫ y, g y)⁻¹ * g x) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

end ConformalQFT.Twist
