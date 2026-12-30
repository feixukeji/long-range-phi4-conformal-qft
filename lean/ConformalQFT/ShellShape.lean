import ConformalQFT.ShellShapeProjection
import ConformalQFT.ShellShapeTransfer

/-! The continuum shell profile is the angular-frequency Fourier transform
of a compactly supported nonnegative radial Schwartz function. -/

namespace ConformalQFT.Lattice.Shell

open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap FourierTransform InnerProductSpace Real

namespace Shape

private lemma cos_identity {H : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hF : ∀ P : R4, 𝓕 (toC H) ((2*π)⁻¹ • P) = ↑((F ‖P‖)^2 : ℝ)) (p : R3) (t : ℝ) :
    (∫ z, (Real.cos (t*z.1) : ℂ) * amplitude H p z) = ↑((F (radial ‖p‖ t))^2 : ℝ) := by
  have he (a : ℝ) : (∫ z, wave (a*z.1) * amplitude H p z) =
      (↑((F (radial ‖p‖ a))^2 : ℝ) : ℂ) := by
    have hnorm : radial ‖p‖ a = ‖pack a p‖ := by
      rw [radial, add_comm, ← pack_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, ← hF, angular, ← coord_preserving.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [coord_apply, amplitude, pack_inner, wave_add, mul_comm a, mul_assoc]
  have hi (a : ℝ) : Integrable (fun z : ℝ × R3 => wave (a*z.1) * amplitude H p z) := by
    have hc : Continuous (fun z : ℝ × R3 => wave (a*z.1)) := by unfold wave; fun_prop
    exact (amplitude_int H p).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun _ => (wave_norm _).le)
  have hh := integral_add (hi t) (hi (-t))
  rw [he, he, show radial ‖p‖ (-t) = radial ‖p‖ t by simp [radial], ← two_mul] at hh
  simp_rw [neg_mul, ← add_mul, wave_cos, mul_assoc, integral_const_mul] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hh

lemma transform {H : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)} {s : ℝ} (hs : s ∈ Ioo (1/2:ℝ) 1)
    (hz : ∀ x, 1/128 ≤ ‖x‖ → H x = 0)
    (hF : ∀ P : R4, 𝓕 (toC H) ((2*π)⁻¹ • P) = ↑((F ‖P‖)^2 : ℝ)) (p : R3) :
    (∫ x, wave ⟪x,p⟫_ℝ * (project s H x : ℂ)) = (profile F s ‖p‖ : ℂ) := by
  rw [project_transform hs hz]
  exact transfer hs F ‖p‖ _ (amplitude_continuous H p).measurable (amplitude_int H p)
    (kernel_amplitude_int hs hz p) (cos_identity hF p)

lemma radial_of_transform (u : 𝓢(R3,ℝ)) (G : ℝ → ℝ)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (G ‖p‖ : ℂ))
    (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : u (A x) = u x := by
  let v := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv (toC u)
  have hft (p : R3) : 𝓕 v p = 𝓕 (toC u) (A p) :=
    Real.fourier_comp_linearIsometry A (toC u : R3 → ℂ) p
  have he : 𝓕 v = 𝓕 (toC u) := by
    ext1 p
    rw [hft]
    have h (q : R3) : 𝓕 (toC u) q = (G ‖(2*π) • q‖ : ℂ) := by
      simpa only [inv_smul_smul₀ (by positivity : (2:ℝ)*π ≠ 0)] using hu ((2*π) • q)
    rw [h, h p, ← A.map_smul, A.norm_map]
  have hv : v = toC u := by
    simpa only [FourierTransform.fourierInv_fourier_eq] using
      congrArg (fun w : 𝓢(R3,ℂ) => 𝓕⁻ w) he
  exact Complex.ofReal_injective (congrArg (fun w : 𝓢(R3,ℂ) => w x) hv)

end Shape

theorem profile_shape {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hn : ∀ x, 0 ≤ B x) (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    {s : ℝ} (hs : s ∈ Ioo (1/2:ℝ) 1) :
    ∃ u : 𝓢(R3,ℝ), (∀ x, 0 ≤ u x) ∧ (∀ x, 1/128 ≤ ‖x‖ → u x = 0) ∧
      (∀ A : R3 ≃ₗᵢ[ℝ] R3, ∀ x, u (A x) = u x) ∧
      ∀ p : R3, 𝓕 (toC u) ((2*Real.pi)⁻¹ • p) = (profile F s ‖p‖ : ℂ) := by
  obtain ⟨H, hpos, hz, he⟩ := Shape.convolution_square hn hB hF
  let u := (Shape.project_compact s hz).toSchwartzMap (Shape.project_smooth hs hz)
  have hu (p : R3) : 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ) :=
    (Shape.angular u p).trans (Shape.transform hs hz he p)
  exact ⟨u, Shape.project_nonneg hs hpos, Shape.project_zero s hz,
    Shape.radial_of_transform u (profile F s) hu, hu⟩

end ConformalQFT.Lattice.Shell
