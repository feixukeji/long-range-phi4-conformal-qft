import ConformalQFT.SpinExpEstimate

/-! Volume-uniform exponential moments of a spin in bounded external fields. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set
open Griffiths Griffiths.SpinExp

/-- The weighted finite-dimensional estimate gives a uniform bound even
for the exponential of the square. Outside the volume the spin is zero. -/
theorem spin_square_exponential {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m H : ℝ) :
    ∃ C > (0:ℝ), ∀ h ∈ Icc (0:ℝ) H, ∀ (E : Finset Site) (x : Site),
      Integrable (fun σ => Real.exp ((σ x)^2)) (finiteLaw s g m h E) ∧
      (∫ σ, Real.exp ((σ x)^2) ∂finiteLaw s g m h E) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := uniform_bound hs hg m H
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun h hh E x => ?_⟩
  let f (t : Space E) := W s g m h t * Real.exp ((replace E 0 t x)^2)
  have hZ := partition_pos hs hg m h E
  have hf : Integrable f ∧ (∫ t, f t) ≤ max 1 C * partition s g m h E := by
    by_cases hx : x ∈ E
    · let i : E := ⟨x, hx⟩
      have hle (t : Space E) : f t ≤ weighted s g m h i t := by
        unfold f weighted test
        rw [replace, dif_pos hx]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (sq_nonneg _)))
          (Real.exp_pos _).le
      have hi := weighted_int hs hg m h i
      have hfi : Integrable f := by
        refine hi.mono' ?_ (ae_of_all _ fun t => ?_)
        · have hm : Measurable (fun t => replace E 0 t x) :=
            (measurable_pi_apply x).comp (replace_measurable E)
          exact (weight_integrable hs hg m h E).1.mul (hm.pow_const 2).exp.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le :
            0 ≤ f t)]
          exact hle t
      exact ⟨hfi, (integral_mono hfi hi hle).trans ((hbound h hh E i).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ.le))⟩
    · have he : f = W s g m h := by funext t; simp [f, replace, hx]
      rw [he]
      exact ⟨weight_integrable hs hg m h E, le_mul_of_one_le_left hZ.le (le_max_left _ _)⟩
  have hm : Measurable (fun σ : Spin => Real.exp ((σ x)^2)) := by fun_prop
  rw [finiteLaw, free_density, integrable_map_measure hm.aestronglyMeasurable
      (replace_measurable E).aemeasurable, integral_map (replace_measurable E).aemeasurable
      hm.aestronglyMeasurable, integrable_tilted_iff (f := logW s g m h)
      (weight_integrable hs hg m h E), integral_tilted]
  refine ⟨hf.1, ?_⟩
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  exact (div_le_iff₀ hZ).mpr hf.2

/-- Arbitrary real exponential parameters are allowed, with a constant
independent of the finite volume, the site and the field in `[0,H]`. -/
theorem spin_exponential {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (H : ℝ) (b : ℝ) :
    ∃ C > (0:ℝ), ∀ h ∈ Icc (0:ℝ) H, ∀ (E : Finset Site) (x : Site),
      Integrable (fun σ => Real.exp (b * |σ x|)) (finiteLaw s g m h E) ∧
      (∫ σ, Real.exp (b * |σ x|) ∂finiteLaw s g m h E) ≤ C := by
  obtain ⟨C, hC, h⟩ := spin_square_exponential hs hg m H
  refine ⟨Real.exp (b^2/4) * C, by positivity, fun u hu E x => ?_⟩
  obtain ⟨hi, hbound⟩ := h u hu E x
  have hle (σ : Spin) : Real.exp (b * |σ x|) ≤ Real.exp (b^2/4) * Real.exp ((σ x)^2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (b - 2*|σ x|), sq_abs (σ x)]
  have hd := hi.const_mul (Real.exp (b^2/4))
  have hi' : Integrable (fun σ => Real.exp (b * |σ x|)) (finiteLaw s g m u E) := by
    refine hd.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle σ
  refine ⟨hi', (integral_mono hi' hd hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le

end ConformalQFT.Lattice
