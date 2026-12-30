import ConformalQFT.SpinConditionalIntegral
import ConformalQFT.SpinSpecification

/-! Exact finite-volume consistency for the free-boundary lattice law. -/

namespace ConformalQFT.Lattice

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace SpinConditional

lemma update_union {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    {D E : Finset Site} (hd : Disjoint D E) (f : Spin →ᵇ ℝ) :
    (∫ σ, update s g m h E f σ ∂finiteLaw s g m h (D ∪ E)) =
      ∫ σ, f σ ∂finiteLaw s g m h (D ∪ E) := by
  have hp (σ : Spin) := specification_probability hs hg m h E σ
  have hb (σ : Spin) : ‖update s g m h E f σ‖ ≤ ‖f‖ := by
    rw [update, Spec.as_law]
    exact Spec.bound hs hg m E f (σ, Spec.field s h E σ)
  rw [free_integral hs hg m h hd (update s g m h E f) (specification_measurable s g m h E f) hb,
      free_integral hs hg m h hd _ f.continuous.measurable f.norm_coe_le_norm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have := hp (replace D 0 u)
  simp only [update_replace, normalized_integral]

end SpinConditional

theorem finite_conditional {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    {E F : Finset Site} (hEF : E ⊆ F) (f : Spin →ᵇ ℝ) :
    (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m h E σ) ∂finiteLaw s g m h F) =
      ∫ σ, f σ ∂finiteLaw s g m h F := by
  have hd : Disjoint (F \ E) E :=
    Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2
  simpa only [Finset.sdiff_union_of_subset hEF, SpinConditional.update] using
    SpinConditional.update_union hs hg m h hd f

end ConformalQFT.Lattice
