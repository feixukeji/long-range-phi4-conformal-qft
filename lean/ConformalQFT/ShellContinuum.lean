import ConformalQFT.ShellPartition

/-! The homogeneous continuum profile uses the same four-dimensional
cutoff as the lattice. Its integral at nonzero frequency has coefficient one. -/
open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice.Shell
noncomputable section
set_option maxHeartbeats 1400000

def flat (s t : ℝ) := coeff s * (2*t) * (t^2)^(-s)
def radial (r t : ℝ) := Real.sqrt (r^2 + t^2)
def profile (F : ℝ → ℝ) (s r : ℝ) := ∫ t in Ioi 0, flat s t * F (radial r t)^2
def ratio (s x : ℝ) := (mass x / x^2)^(-s)

variable {F : ℝ → ℝ} {s r ℓ : ℝ}

lemma flat_pos (hs : s ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : 0 < t) : 0 < flat s t :=
  mul_pos (mul_pos (coeff_pos hs) (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)

lemma flat_scale (s : ℝ) (hℓ : 0 < ℓ) (t : ℝ) :
    flat s (ℓ*t) = ℓ * (ℓ^(2*s))⁻¹ * flat s t := by
  have he : (ℓ^2)^(-s) = (ℓ^(2*s))⁻¹ := by
    rw [Real.rpow_neg (by positivity),← Real.rpow_two ℓ,← Real.rpow_mul hℓ.le]
  rw [flat,flat,mul_pow,Real.mul_rpow (by positivity) (sq_nonneg _),he]
  ring

lemma density_ratio (s : ℝ) {t : ℝ} (ht : 0 < t) :
    density s t = flat s t * ratio s t := by
  rw [density,flat,ratio,Real.div_rpow (mass_pos ht).le (sq_nonneg _)]
  have hn := (Real.rpow_pos_of_pos (sq_pos_of_pos ht) (-s)).ne'
  field_simp

lemma radial_scale (hℓ : 0 < ℓ) (r t : ℝ) :
    radial (ℓ*r) (ℓ*t) = ℓ * radial r t := by
  rw [radial,radial,mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hℓ.le]

lemma band_scaled (F : ℝ → ℝ) (s x : ℝ) (hℓ : 0 < ℓ) :
    (ℓ^(2*s))⁻¹ * band F s ℓ x =
      ∫ t in Ioi 0, flat s t * (ratio s (t/ℓ) * slice F ℓ x (t/ℓ)) := by
  let u (t : ℝ) := flat s t * (ratio s (t/ℓ) * slice F ℓ x (t/ℓ))
  have he := integral_comp_mul_left_Ioi' u 0 hℓ
  rw [mul_zero,smul_eq_mul] at he
  rw [← he,band,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [u,flat_scale s hℓ,mul_div_cancel_left₀ _ hℓ.ne',density_ratio s (show 0 < t from ht)]
  ring

lemma flat_integral (hs : s ∈ Ioo (0:ℝ) 1) (hr : 0 < r) :
    IntegrableOn (fun t => flat s t / (radial r t)^2) (Ioi 0) ∧
    (∫ t in Ioi 0, flat s t / (radial r t)^2) = (r^2)^(-s) := by
  let f (u : ℝ) := coeff s * (u^(-s) * (u+r^2)⁻¹)
  have hh : (fun t : ℝ => t^2) '' Ioi 0 = Ioi 0 := by
    refine subset_antisymm (image_subset_iff.mpr fun t ht =>
      sq_pos_of_pos (show 0 < t from ht)) ?_
    intro u hu
    exact ⟨Real.sqrt u,Real.sqrt_pos.mpr hu,Real.sq_sqrt (le_of_lt hu)⟩
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*t) (Ioi 0) t := by
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Ioi 0)
  have hm : MonotoneOn (fun t : ℝ => t^2) (Ioi 0) :=
    fun _ hx _ _ h => pow_le_pow_left₀ (le_of_lt hx) h _
  obtain ⟨hi,he⟩ := stieltjes hs (sq_pos_of_pos hr)
  change IntegrableOn f (Ioi 0) at hi
  change (∫ t in Ioi 0, f t) = _ at he
  rw [← hh,integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd hm] at hi
  rw [← hh,integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd hm] at he
  have heq (t : ℝ) : flat s t / (radial r t)^2 = (2*t) • f (t^2) := by
    unfold flat radial f
    rw [Real.sq_sqrt (by positivity),add_comm (r^2),smul_eq_mul]
    ring
  simp_rw [heq]
  exact ⟨hi,he⟩

theorem profile_partition (hs : s ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hm : Measurable F) (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    IntegrableOn (fun ℓ => ℓ^(2*s) * profile F s (ℓ*r) / ℓ) (Ioi 0) ∧
      (∫ ℓ in Ioi (0:ℝ), ℓ^(2*s) * profile F s (ℓ*r) / ℓ) = (r^2)^(-s) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f (t ℓ : ℝ) := flat s t * ℓ * F (ℓ * radial r t)^2
  have hv (t : ℝ) : (∫ ℓ, f t ℓ ∂μ) = flat s t / (radial r t)^2 :=
    length_identity hF (Real.sqrt_pos.mpr (by positivity)) _
  have hmeas : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f flat radial
    fun_prop
  have hi : ∀ᵐ t ∂μ, Integrable (f t) μ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Integrable.of_integral_ne_zero ?_
    rw [hv]
    exact (div_pos (flat_pos hs ht) (sq_pos_of_pos (Real.sqrt_pos.mpr (by positivity)))).ne'
  obtain ⟨h₁,h₂⟩ := flat_integral hs hr
  have hj : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨hi,?_⟩
    refine h₁.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      (hv t).symm.trans (setIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ => ?_))
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (flat_pos hs ht).le (le_of_lt hℓ))
      (sq_nonneg _))).symm
  have he : EqOn (fun ℓ => ℓ^(2*s) * profile F s (ℓ*r) / ℓ)
      (fun ℓ => ∫ t, f t ℓ ∂μ) (Ioi 0) := by
    intro ℓ hℓ
    have hl : 0 < ℓ := hℓ
    have hu := integral_comp_mul_left_Ioi'
      (fun u => flat s u * F (radial (ℓ*r) u)^2) 0 hl
    rw [mul_zero,smul_eq_mul] at hu
    dsimp only [profile]
    rw [← hu,← integral_const_mul,← integral_const_mul,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [f,flat_scale s hl,radial_scale hl]
    have hn := (Real.rpow_pos_of_pos hl (2*s)).ne'
    field_simp
  refine ⟨IntegrableOn.congr_fun hj.integral_prod_right he.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,← integral_integral_swap hj,← h₂]
  exact integral_congr_ae (ae_of_all _ hv)

end
end ConformalQFT.Lattice.Shell
