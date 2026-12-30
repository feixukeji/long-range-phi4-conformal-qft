import ConformalPhi4.UV.Noise
import ConformalPhi4.FourCov2
import ConformalQFT.ShellShapeSpace

/-! The reference shell is the convolution square of the radial noise
kernel. Its spectrum uses the Fourier convention with phase `-2πi⟪x,p⟫`. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4 Flow.FC
open scoped Real FourierTransform SchwartzMap

open scoped ComplexConjugate in
private lemma reference_conj {G : 𝓢(R3,ℝ)}
    (hr : ∀ (A : R3 ≃ₗᵢ[ℝ] R3) x, G (A x) = G x) (p : R3) :
    conj (𝓕 (toC G) p) = 𝓕 (toC G) p := by
  have he : 𝓕 (toC G) (-p) = 𝓕 (toC G) p := FourCov.ft_rad hr (norm_neg p)
  refine Eq.trans ?_ he
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_right,
    toC, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    Complex.conj_ofReal, Complex.conj_I, map_neg, mul_neg, Complex.ofReal_neg, neg_mul]

private lemma reference_square {D : DCutoff} {G : 𝓢(R3,ℝ)}
    (hG : ∀ x, D.g x = G x) (hr : ∀ (A : R3 ≃ₗᵢ[ℝ] R3) x, G (A x) = G x) :
    ∃ v : 𝓢(R3,ℝ), (∀ x, v x = D.u x) ∧
      ∀ p, 𝓕 (toC v) p = (↑(‖𝓕 (toC G) p‖^2) : ℂ) := by
  let Z := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (toC G) (toC G)
  let v : 𝓢(R3,ℝ) := SchwartzMap.postcompCLM Complex.reCLM Z
  have hz (x : R3) : Z x = (D.u x : ℂ) := by
    unfold Z
    rw [SchwartzMap.convolution_apply, convolution_def, DCutoff.u, ← integral_complex_ofReal]
    simp only [hG, Complex.ofReal_mul]
    rfl
  have hv (x : R3) : v x = D.u x := by
    change (Z x).re = _
    rw [hz, Complex.ofReal_re]
  have he : toC v = Z := by
    ext1 x
    change (v x : ℂ) = _
    rw [hv, hz]
  refine ⟨v, hv, fun p => ?_⟩
  rw [he]
  unfold Z
  rw [SchwartzMap.fourier_convolution, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, reference_conj hr]
  rfl

/-- The unit-ray normalization gives the full power law on every nonzero
ray. `FourCov.tau_int` performs the substitution `t = ‖p‖ * r`. -/
private lemma reference_ray {G : 𝓢(R3,ℝ)} {a : ℝ} (ha : 0 < a)
    (hr : ∀ (A : R3 ≃ₗᵢ[ℝ] R3) x, G (A x) = G x)
    (hn : noiseWeight G UV.axis a = 1) {p : R3} (hp : p ≠ 0) :
    (∫ r in Ioi (0:ℝ), r^(a-1) * ‖𝓕 (toC G) (r • p)‖^2) = (2*π*‖p‖)^(-a) := by
  have ht := FourCov.tau_int ha hr (show ‖UV.axis‖ = 1 by simp [UV.axis]) hp
  change FourCov.kap a G UV.axis = 1 at hn
  rw [hn, mul_one, FracGauss.FT_apply] at ht
  have hm : Measurable (fun r : ℝ => r^(a-1) * ‖𝓕 (toC G) (r • p)‖^2) :=
    (measurable_id.pow_const _).mul
      (((𝓕 (toC G)).continuous.comp (continuous_id.smul continuous_const)).norm.pow 2).measurable
  rw [integral_eq_lintegral_of_nonneg_ae _ hm.aestronglyMeasurable, ht,
    ENNReal.toReal_ofReal (by positivity)]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun r h =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt h) _) (sq_nonneg _)

/-- Fourier positivity and full-spectrum normalization of the reference shell. -/
theorem reference_spectrum {D : DCutoff} {s : ℝ} (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hn : UV.Normalized D ((3-2*s)/2)) :
    ∃ v : 𝓢(R3,ℝ), (∀ x, v x = D.u x) ∧ (∀ p, 0 ≤ (𝓕 (toC v) p).re) ∧
      (∀ p, (𝓕 (toC v) p).im = 0) ∧ ∀ p : R3, p ≠ 0 →
      (∫ r in Ioi (0:ℝ), r^(2*s-1) * (𝓕 (toC v) (r • p)).re) = (2*π*‖p‖)^(-(2*s)) := by
  obtain ⟨G,hG,hw⟩ := hn
  rw [show 3-2*((3-2*s)/2) = 2*s by ring] at hw
  have hr (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : G (A x) = G x := by
    rw [← hG, ← hG, D.radial]
  obtain ⟨v,hv,hft⟩ := reference_square hG hr
  refine ⟨v, hv, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · rw [hft, Complex.ofReal_re]
    exact sq_nonneg _
  · rw [hft, Complex.ofReal_im]
  · simp only [hft, Complex.ofReal_re]
    exact reference_ray (by linarith [hs.1]) hr hw hp

end ConformalQFT.Lattice.Shell
