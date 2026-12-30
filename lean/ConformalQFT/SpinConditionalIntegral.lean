import ConformalQFT.SpinConditionalSplit

/-! Fubini and normalization for a free volume written in two blocks. -/

namespace ConformalQFT.Lattice.SpinConditional

open MeasureTheory Set Griffiths
open scoped BoundedContinuousFunction

noncomputable section

variable {s g : ℝ} {D E : Finset Site}

lemma free_integral (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (hd : Disjoint D E)
    (U : Spin → ℝ) (hu : Measurable U) {K : ℝ} (hb : ∀ σ, ‖U σ‖ ≤ K) :
    (∫ σ, U σ ∂finiteLaw s g m h (D ∪ E)) =
      (∫ u : Space D, W s g m h u * ∫ v : Space E,
        Real.exp (-energy s g m h E (replace D 0 u) v) * U (replace E (replace D 0 u) v)) /
        partition s g m h (D ∪ E) := by
  let G (t : Space (D ∪ E)) := W s g m h t * U (replace (D ∪ E) 0 t)
  have hi : Integrable G :=
    (weight_integrable hs hg m h (D ∪ E)).mul_bdd
      (hu.comp (replace_measurable _)).aestronglyMeasurable (ae_of_all _ fun t => hb _)
  have hj : Integrable (G ∘ join hd) (volume.prod volume) :=
    ((join_preserving hd).integrable_comp_emb (join hd).measurableEmbedding).mpr hi
  rw [finiteLaw, integral_map (replace_measurable _).aemeasurable hu.aestronglyMeasurable,
    free_density, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  change (∫ t, G t) / partition s g m h (D ∪ E) = _
  congr 1
  rw [← (join_preserving hd).integral_comp' G]
  change (∫ z, (G ∘ join hd) z ∂volume.prod volume) = _
  rw [integral_prod _ hj]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Function.comp_apply, G, weight_join s g m h hd, replace_join hd,
    mul_assoc, integral_const_mul]

/-- A normalized tilted law integrates the observable to the ratio of the
unnormalized integral and the partition function on that fiber. -/
lemma normalized_integral (s g m h : ℝ) (E : Finset Site) (σ : Spin) (f : Spin →ᵇ ℝ)
    [hp : IsProbabilityMeasure (specification s g m h E σ)] :
    (∫ v, Real.exp (-energy s g m h E σ v) * update s g m h E f σ) =
      ∫ v, Real.exp (-energy s g m h E σ v) * f (replace E σ v) := by
  have hn : (∫ v, Real.exp (-energy s g m h E σ v)) ≠ 0 := by
    intro hz
    have he : (∫ _ : Space E, (1:ℝ) ∂specification s g m h E σ) = 1 := by simp
    rw [specification, integral_tilted] at he
    simp [hz] at he
  rw [integral_mul_const, update, specification, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div, mul_div_cancel₀ _ hn]

end
end ConformalQFT.Lattice.SpinConditional
