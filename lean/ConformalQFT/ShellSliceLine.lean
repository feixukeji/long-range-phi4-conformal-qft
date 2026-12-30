import ConformalQFT.ShellSliceSupport

/-! The normalization of the four-dimensional line restriction for a fixed
transverse frequency. -/

namespace ConformalQFT.Lattice.Shell.Line

open MeasureTheory Set ConformalPhi4
open scoped FourierTransform SchwartzMap Real InnerProductSpace

noncomputable section

private def axis (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1

private def direction (ℓ : ℝ) := (4*ℓ) • axis 0
private def offset (ℓ η : ℝ) := ((2*π)⁻¹ * (ℓ*η)) • axis 1

private def momentum (ℓ η u : ℝ) :=
  (ℓ * (8*π*u)) • axis 0 + (ℓ * η) • axis 1

private lemma line_eq (ℓ η u : ℝ) :
    u • direction ℓ + offset ℓ η = (2*π)⁻¹ • momentum ℓ η u := by
  rw [direction, offset, momentum, smul_add, smul_smul, smul_smul, smul_smul]
  have he : u * (4 * ℓ) = (2 * π)⁻¹ * (ℓ * (8 * π * u)) := by
    field_simp
    ring
  rw [he]

private lemma norm_momentum {ℓ : ℝ} (hℓ : 0 < ℓ) (η u : ℝ) :
    ‖momentum ℓ η u‖ = ℓ * Real.sqrt ((8*π*u)^2 + η^2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, mul_pow, Real.sq_sqrt (by positivity)]
  simp [momentum, axis, mul_pow, sq_abs]
  ring

private lemma line_restriction (H : 𝓢(EuclideanSpace ℝ (Fin 4),ℂ)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (η : ℝ) :
    ∃ g : 𝓢(ℝ,ℂ), ∀ u, g u = 𝓕 H (u • direction ℓ + offset ℓ η) := by
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (axis 0)
  have hT : Isometry T := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← T.map_sub]
    change ‖(x-y) • axis 0‖ = _
    simp [norm_smul, axis]
  let S := SchwartzMap.compSubConstCLM ℂ (-(offset ℓ η)) (𝓕 H)
  let G := SchwartzMap.compCLMOfAntilipschitz ℂ T.hasTemperateGrowth hT.antilipschitz S
  let D : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft
    (Units.mk0 (4*ℓ) (by positivity))
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D G, fun u => ?_⟩
  change 𝓕 H (((4*ℓ)*u) • axis 0 - -(offset ℓ η)) = _
  rw [direction, smul_smul, mul_comm (4*ℓ), sub_neg_eq_add]

lemma exists_square {B : 𝓢(EuclideanSpace ℝ (Fin 4),ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : EuclideanSpace ℝ (Fin 4), 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (η : ℝ) :
    ∃ G : 𝓢(ℝ,ℂ), (∀ u : ℝ, G u = ↑((F (ℓ * Real.sqrt ((8*π*u)^2 + η^2)))^2 : ℝ)) ∧
      ∀ w : ℝ, ℓ/32 < |w| → 𝓕 G w = 0 := by
  obtain ⟨g, hg⟩ := line_restriction (toC B) hℓ η
  have hp (x : EuclideanSpace ℝ (Fin 4)) (hx : toC B x ≠ 0) :
      |⟪x,direction ℓ⟫_ℝ| ≤ ℓ/64 := by
    have hx' : ‖x‖ < 1/256 := by
      by_contra! h
      apply hx
      change (B x : ℂ) = 0
      rw [hB x h, Complex.ofReal_zero]
    have hi : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    simp only [direction, real_inner_smul_right, axis, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul, abs_mul, abs_of_pos (by positivity : 0 < 4*ℓ)]
    nlinarith [mul_lt_mul_of_pos_left (hi.trans_lt hx') hℓ]
  refine ⟨square g, fun u => ?_, fun w hw => square_support hp hg (by linarith)⟩
  rw [square_apply, hg, line_eq, hF, norm_momentum hℓ, Complex.ofReal_pow, ← sq]

end
end ConformalQFT.Lattice.Shell.Line
