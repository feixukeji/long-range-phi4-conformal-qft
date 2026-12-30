import ConformalQFT.ShellShapeKernel

/-! The power-law transform identity with a complex amplitude. Nonnegative
mixtures give the absolute bounds for both uses of Fubini. -/

namespace ConformalQFT.Lattice.Shell.Shape

open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap FourierTransform InnerProductSpace

noncomputable section

private lemma mixture {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (k : X → Y → ℝ) (G : X → ℂ) (D : X → ℝ)
    (hm : Measurable (Function.uncurry k)) (hg : Measurable G)
    (hi : Integrable (fun x => (D x : ℂ) * G x) μ)
    (hk : ∀ᵐ x ∂μ, Integrable (k x) ν ∧ (∀ᵐ y ∂ν, 0 ≤ k x y) ∧ (∫ y, k x y ∂ν) = D x) :
    (∫ x, (D x : ℂ) * G x ∂μ) = ∫ y, ∫ x, (k x y : ℂ) * G x ∂μ ∂ν := by
  let A (x : X) (y : Y) := (k x y : ℂ) * G x
  have hA : Integrable (Function.uncurry A) (μ.prod ν) := by
    have hmeas : Measurable (Function.uncurry A) :=
      (Complex.continuous_ofReal.measurable.comp hm).mul (hg.comp measurable_fst)
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, hi.norm.congr ?_⟩
    · filter_upwards [hk] with x hx
      exact (hx.1.ofReal (𝕜 := ℂ)).mul_const (G x)
    · filter_upwards [hk] with x hx
      have hd : 0 ≤ D x := hx.2.2 ▸ integral_nonneg_of_ae hx.2.1
      simp only [Function.uncurry, A, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd,
        integral_mul_const]
      congr 1
      rw [← hx.2.2]
      exact integral_congr_ae (hx.2.1.mono fun y hy => (Real.norm_of_nonneg hy).symm)
  rw [← integral_integral_swap (f := A) hA]
  refine integral_congr_ae ?_
  filter_upwards [hk] with x hx
  simp only [A, integral_mul_const, integral_complex_ofReal, hx.2.2]

variable {s : ℝ}

private lemma frequency_mix (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioo (1/2:ℝ) 1) (r : ℝ) :
    (profile F s r : ℂ) = ∫ q in Ioi (0:ℝ), (mix s q : ℂ) *
      ∫ t in Ioi (0:ℝ), (Real.exp (-(t*q)) : ℂ) * (↑((F (radial r t))^2 : ℝ) : ℂ) := by
  let k (t q : ℝ) := mix s q * Real.exp (-(t*q))
  let G (t : ℝ) := (↑((F (radial r t))^2 : ℝ) : ℂ)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hk : ∀ᵐ t ∂μ, Integrable (k t) μ ∧ (∀ᵐ q ∂μ, 0 ≤ k t q) ∧ (∫ q, k t q ∂μ) = flat s t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have he : (∫ q, k t q ∂μ) = flat s t := flat_mix hs ht
    exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (flat_pos (exponent hs) ht).ne'),
      ae_restrict_of_forall_mem measurableSet_Ioi fun q hq =>
        mul_nonneg (mix_pos hs hq).le (Real.exp_pos _).le, he⟩
  have hi : Integrable (fun t => (flat s t : ℂ) * G t) μ := by
    simp only [G, ← Complex.ofReal_mul]
    exact Integrable.ofReal (𝕜 := ℂ) (profile_integrable F hs r)
  have hm : Measurable (Function.uncurry k) := by unfold Function.uncurry k mix; fun_prop
  have hg : Measurable G := by
    have := F.continuous.measurable
    unfold G radial
    fun_prop
  have he := mixture k G (flat s) hm hg hi hk
  simpa only [profile, ← integral_complex_ofReal, k, G, μ, Complex.ofReal_mul, mul_assoc,
    integral_const_mul] using he

private lemma position_mix (hs : s ∈ Ioo (1/2:ℝ) 1) (G : ℝ × R3 → ℂ)
    (hg : Measurable G) (hi : Integrable (fun z => (kernel s z.1 : ℂ) * G z)) :
    (∫ z, (kernel s z.1 : ℂ) * G z) = ∫ q in Ioi (0:ℝ), (mix s q : ℂ) *
      ∫ z, (poisson q z.1 : ℂ) * G z := by
  let k (z : ℝ × R3) (q : ℝ) := mix s q * poisson q z.1
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hz : ∀ᵐ z : ℝ × R3 ∂volume, z.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:ℝ))
  have hk : ∀ᵐ z ∂volume, Integrable (k z) μ ∧ (∀ᵐ q ∂μ, 0 ≤ k z q) ∧
      (∫ q, k z q ∂μ) = kernel s z.1 := by
    filter_upwards [hz] with z hz'
    obtain ⟨he, h⟩ := kernel_mix hs hz'
    exact ⟨h, ae_restrict_of_forall_mem measurableSet_Ioi fun q (hq : 0 < q) =>
      mul_nonneg (mix_pos hs hq).le (by unfold poisson; positivity), he⟩
  have hm : Measurable (Function.uncurry k) := by unfold Function.uncurry k mix poisson; fun_prop
  have he := mixture k G (fun z => kernel s z.1) hm hg hi hk
  simpa only [k, μ, Complex.ofReal_mul, mul_assoc, integral_const_mul] using he

private lemma cosine_transform {q : ℝ} (hq : 0 < q) (G : ℝ × R3 → ℂ) (hg : Integrable G) :
    (∫ t in Ioi (0:ℝ), (Real.exp (-(t*q)) : ℂ) *
      ∫ z, (Real.cos (t*z.1) : ℂ) * G z) = ∫ z, (poisson q z.1 : ℂ) * G z := by
  let A (t : ℝ) (z : ℝ × R3) := (↑(Real.exp (-(t*q)) * Real.cos (t*z.1)) : ℂ) * G z
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hi : Integrable (fun t => Real.exp (-(t*q))) μ := by
    simpa only [neg_mul, mul_comm q] using! integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
  have ha : Integrable (Function.uncurry A) (μ.prod volume) := by
    have hm : Measurable (fun z : ℝ × (ℝ × R3) =>
        (↑(Real.exp (-(z.1*q)) * Real.cos (z.1*z.2.1)) : ℂ)) := by fun_prop
    refine (hi.mul_prod hg.norm).mono' (hm.aestronglyMeasurable.mul hg.1.comp_snd) ?_
    refine ae_of_all _ fun z => ?_
    simp only [Function.uncurry, A, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.abs_cos_le_one _)) (norm_nonneg _)
  calc
    _ = ∫ t, ∫ z, A t z ∂volume ∂μ := by
      simp only [μ, A, Complex.ofReal_mul, mul_assoc, integral_const_mul]
    _ = ∫ z, ∫ t, A t z ∂μ := integral_integral_swap (f := A) ha
    _ = _ := by simp only [A, μ, integral_mul_const, integral_complex_ofReal, laplace_cos hq]

lemma transfer (hs : s ∈ Ioo (1/2:ℝ) 1) (F : 𝓢(ℝ,ℝ)) (r : ℝ) (G : ℝ × R3 → ℂ)
    (hm : Measurable G) (hg : Integrable G)
    (hi : Integrable (fun z => (kernel s z.1 : ℂ) * G z))
    (hcos : ∀ t : ℝ, (∫ z, (Real.cos (t*z.1) : ℂ) * G z) = ↑((F (radial r t))^2 : ℝ)) :
    (∫ z, (kernel s z.1 : ℂ) * G z) = (profile F s r : ℂ) := by
  rw [position_mix hs G hm hi, frequency_mix F hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  rw [← cosine_transform hq G hg]
  simp only [hcos]

end
end ConformalQFT.Lattice.Shell.Shape
