import ConformalQFT.ShellShapeKernel
import ConformalQFT.ShellShapeSpace

/-! Project the convolution onto three dimensions with the positive position
weight. Smoothness follows from the parameter-dependent convolution theorem. -/

namespace ConformalQFT.Lattice.Shell.Shape

open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap FourierTransform InnerProductSpace ContDiff Real

noncomputable section

variable {s : ℝ} {H : 𝓢(R4,ℝ)}

def project (s : ℝ) (H : 𝓢(R4,ℝ)) (x : R3) :=
  ∫ y : ℝ, kernel s y * H (pack y x)

lemma project_nonneg (hs : s ∈ Ioo (1/2:ℝ) 1) (hn : ∀ x, 0 ≤ H x) (x : R3) :
    0 ≤ project s H x :=
  integral_nonneg fun y => mul_nonneg (kernel_nonneg hs y) (hn _)

lemma project_zero (s : ℝ) (hz : ∀ x, 1/128 ≤ ‖x‖ → H x = 0) (x : R3)
    (hx : 1/128 ≤ ‖x‖) : project s H x = 0 := by
  unfold project
  simp only [fun y => hz (pack y x) (hx.trans (pack_right y x)), mul_zero, integral_zero]

lemma project_compact (s : ℝ) (hz : ∀ x, 1/128 ≤ ‖x‖ → H x = 0) :
    HasCompactSupport (project s H) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:R3) (1/128)) fun x hx =>
    project_zero s hz x ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

lemma project_smooth (hs : s ∈ Ioo (1/2:ℝ) 1) (hz : ∀ x, 1/128 ≤ ‖x‖ → H x = 0) :
    ContDiff ℝ ∞ (project s H) := by
  let g (x : R3) (y : ℝ) := H (pack (-y) x)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    H.smooth'.comp (pack_smooth.comp (contDiff_snd.neg.prodMk contDiff_fst))
  have hk (x : R3) (y : ℝ) (_ : x ∈ (univ : Set R3))
      (hy : y ∉ Metric.closedBall (0:ℝ) (1/128)) : g x y = 0 := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact hz _ (hy.le.trans (by simpa only [norm_neg] using pack_left (-y) x))
  have h := contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.mul ℝ ℝ)
    (v := fun _ : R3 => (0:ℝ)) (n := ⊤) contDiffOn_const isOpen_univ
    (isCompact_closedBall _ _) hk (kernel_locally hs) hg.contDiffOn
  rw [← contDiffOn_univ]
  simpa only [convolution_def, g, zero_sub, neg_neg] using! h

def wave (v : ℝ) := Complex.exp (↑(-v) * Complex.I)

lemma wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  unfold wave
  rw [neg_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_norm (v : ℝ) : ‖wave v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_cos (v : ℝ) : wave v + wave (-v) = 2 * (Real.cos v : ℂ) := by
  rw [wave, wave, neg_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

def amplitude (H : 𝓢(R4,ℝ)) (p : R3) (z : ℝ × R3) :=
  wave ⟪z.2,p⟫_ℝ * (H (pack z.1 z.2) : ℂ)

lemma amplitude_continuous (H : 𝓢(R4,ℝ)) (p : R3) : Continuous (amplitude H p) := by
  have hc : Continuous (fun z : ℝ × R3 => H (pack z.1 z.2)) := H.continuous.comp pack_smooth.continuous
  unfold amplitude wave
  refine Continuous.mul ?_ (Complex.continuous_ofReal.comp hc)
  fun_prop

lemma amplitude_int (H : 𝓢(R4,ℝ)) (p : R3) : Integrable (amplitude H p) := by
  have hi : Integrable (H ∘ coord) := (coord_preserving.integrable_comp_emb
    coord.measurableEmbedding).mpr H.integrable
  refine hi.norm.mono' (amplitude_continuous H p).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [amplitude, norm_mul, wave_norm, one_mul, Complex.norm_real,
    Function.comp_apply, coord_apply, le_refl]

lemma kernel_amplitude_int (hs : s ∈ Ioo (1/2:ℝ) 1)
    (hz : ∀ x, 1/128 ≤ ‖x‖ → H x = 0) (p : R3) :
    Integrable (fun z : ℝ × R3 => (kernel s z.1 : ℂ) * amplitude H p z) := by
  let A := Metric.closedBall (0:ℝ) (1/128)
  let C := Metric.closedBall (0:R3) (1/128)
  let M := SchwartzMap.seminorm ℝ 0 0 H
  have hA : Integrable (A.indicator (kernel s)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((kernel_locally hs).integrableOn_isCompact (isCompact_closedBall _ _))
  have hC : Integrable (C.indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hm : Measurable (kernel s) := by unfold kernel; fun_prop
  refine (hA.mul_prod hC).norm.mono'
    (((Complex.continuous_ofReal.measurable.comp (hm.comp measurable_fst)).mul
      (amplitude_continuous H p).measurable).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  simp only [amplitude, norm_mul, wave_norm, one_mul, Complex.norm_real]
  by_cases h : 1/128 ≤ ‖pack z.1 z.2‖
  · rw [hz _ h, norm_zero, mul_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha : z.1 ∈ A := mem_closedBall_zero_iff.mpr ((pack_left _ _).trans (le_of_not_ge h))
  have hc : z.2 ∈ C := mem_closedBall_zero_iff.mpr ((pack_right _ _).trans (le_of_not_ge h))
  rw [indicator_of_mem ha, indicator_of_mem hc]
  exact mul_le_mul_of_nonneg_left
    ((SchwartzMap.norm_le_seminorm ℝ H _).trans (le_abs_self M)) (norm_nonneg _)

lemma angular {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (u : 𝓢(V,ℝ)) (p : V) :
    𝓕 (toC u) ((2*π)⁻¹ • p) = ∫ x, wave ⟪x,p⟫_ℝ * (u x : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have he (x : V) : -2 * π * ⟪x, (2*π)⁻¹ • p⟫_ℝ = -⟪x,p⟫_ℝ := by
    rw [real_inner_smul_right, neg_mul, neg_mul, mul_inv_cancel_left₀ (by positivity)]
  simp only [he, smul_eq_mul, wave]
  rfl

lemma project_transform (hs : s ∈ Ioo (1/2:ℝ) 1)
    (hz : ∀ x, 1/128 ≤ ‖x‖ → H x = 0) (p : R3) :
    (∫ x, wave ⟪x,p⟫_ℝ * (project s H x : ℂ)) =
      ∫ z, (kernel s z.1 : ℂ) * amplitude H p z := by
  rw [Measure.volume_eq_prod ℝ R3, integral_prod_symm _ (kernel_amplitude_int hs hz p)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [project, ← integral_complex_ofReal, ← integral_const_mul, amplitude, Complex.ofReal_mul]
  exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)

end
end ConformalQFT.Lattice.Shell.Shape
