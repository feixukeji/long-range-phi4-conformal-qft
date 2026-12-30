import ConformalQFT.ShellBump
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The convolution square and the splitting of Euclidean volume into one
transverse coordinate and the three physical coordinates. -/

namespace ConformalQFT.Lattice.Shell.Shape

open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap FourierTransform InnerProductSpace Real ContDiff

noncomputable section

lemma convolution_square {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hn : ∀ x, 0 ≤ B x) (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ)) :
    ∃ H : 𝓢(R4,ℝ), (∀ x, 0 ≤ H x) ∧ (∀ x, 1/128 ≤ ‖x‖ → H x = 0) ∧
      ∀ p : R4, 𝓕 (toC H) ((2*π)⁻¹ • p) = ↑((F ‖p‖)^2 : ℝ) := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let Z := SchwartzMap.convolution L (toC B) (toC B)
  let H : 𝓢(R4,ℝ) := SchwartzMap.postcompCLM Complex.reCLM Z
  have hz (x : R4) : Z x = (↑(∫ y, B y * B (x-y)) : ℂ) := by
    unfold Z
    rw [SchwartzMap.convolution_apply, convolution_def, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
    rfl
  have he (x : R4) : H x = ∫ y, B y * B (x-y) := by
    change (Z x).re = _
    rw [hz, Complex.ofReal_re]
  have hc : toC H = Z := by
    ext1 x
    change (H x : ℂ) = _
    rw [he, hz]
  refine ⟨H, fun x => ?_, fun x hx => ?_, fun p => ?_⟩
  · rw [he]
    exact integral_nonneg fun y => mul_nonneg (hn _) (hn _)
  · rw [he]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hy : 1/256 ≤ ‖y‖
    · rw [hB y hy, zero_mul]
    · have ht : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
      rw [hB (x-y) (by linarith), mul_zero]
  · rw [hc]
    unfold Z
    rw [SchwartzMap.fourier_convolution]
    change 𝓕 (toC B) ((2*π)⁻¹ • p) * 𝓕 (toC B) ((2*π)⁻¹ • p) = _
    rw [hF, Complex.ofReal_pow, sq]

def pack (y : ℝ) (x : R3) : R4 := !₂[y, x 0, x 1, x 2]

lemma pack_inner (y t : ℝ) (x p : R3) :
    ⟪pack y x, pack t p⟫_ℝ = y*t + ⟪x,p⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three, pack, mul_comm, add_assoc]

lemma pack_norm (y : ℝ) (x : R3) : ‖pack y x‖^2 = y^2 + ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, pack_inner, real_inner_self_eq_norm_sq, sq y]

lemma pack_left (y : ℝ) (x : R3) : ‖y‖ ≤ ‖pack y x‖ := PiLp.norm_apply_le (pack y x) 0

lemma pack_right (y : ℝ) (x : R3) : ‖x‖ ≤ ‖pack y x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), pack_norm]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma pack_smooth : ContDiff ℝ ∞ (Function.uncurry pack) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [Function.uncurry, pack] <;> fun_prop

def coord : (ℝ × R3) ≃ᵐ R4 :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)))

lemma coord_preserving : MeasurePreserving coord volume volume := by
  have h₁ : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      volume volume := (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 3))
  exact ((PiLp.volume_preserving_toLp (Fin 4)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm).comp h₁

lemma coord_apply (z : ℝ × R3) : coord z = pack z.1 z.2 := by
  ext i
  simp only [coord, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero]
  fin_cases i <;> simp [pack] <;> rfl

end
end ConformalQFT.Lattice.Shell.Shape
