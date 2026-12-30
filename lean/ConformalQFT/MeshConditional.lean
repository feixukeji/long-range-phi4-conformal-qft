import ConformalQFT.MeshSpecification
import ConformalQFT.SpinConditional

/-! Finite-volume conditional equations for an even kinetic kernel.
The positive quartic coupling ensures integrability on every fiber. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Griffiths
open scoped BoundedContinuousFunction

noncomputable def restriction (K : Site → ℝ) (E : Finset Site) : Matrix E E ℝ :=
  Matrix.of fun i j => K (i.val-j.val)

noncomputable def exterior (K : Site → ℝ) (V E : Finset Site) (σ : Spin) : Space E :=
  fun i => ∑ y ∈ V \ E, -K (i.val-y) * σ y

variable {K : Site → ℝ} {D E : Finset Site}

private noncomputable def boundaryField (K : Site → ℝ) (E : Finset Site) (u : Space D) :
    Space E := fun j => ∑ i : D, -K (j.val-i.val) * u i

private lemma exterior_replace (K : Site → ℝ) (hd : Disjoint D E) (u : Space D) (v : Space E) :
    exterior K (D ∪ E) E (replace E (replace D 0 u) v) = boundaryField K E u := by
  funext j
  rw [exterior, Finset.union_sdiff_cancel_right hd, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := Finset.disjoint_left.mp hd i.property
  simp only [replace, dif_neg he, dif_pos i.property]

/-- Both orientations of a crossing pair give the same contribution. -/
private lemma crossing (hk : ∀ z, K (-z) = K z) (u : Space D) (v : Space E) :
    (∑ i : D, ∑ j : E, u i * K (i.val-j.val) * v j) +
    (∑ j : E, ∑ i : D, v j * K (j.val-i.val) * u i) =
      -2 * ∑ j : E, v j * boundaryField K E u j := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [boundaryField, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hk (i.val-j.val), neg_sub]
  ring

private lemma logDensity_join (hk : ∀ z, K (-z) = K z) (s g m : ℝ)
    (hd : Disjoint D E) (u : Space D) (v : Space E) :
    logDensity s g m (restriction K (D ∪ E)) 0 (SpinConditional.join hd (u,v)) =
      logDensity s g m (restriction K D) 0 u +
      logDensity s g m (restriction K E) (boundaryField K E u) v := by
  simp only [logDensity, quadratic, SpinConditional.sum_join hd, SpinConditional.join_left,
    SpinConditional.join_right, Pi.zero_apply, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const_zero]
  simp only [restriction, Matrix.of_apply, SpinConditional.left, SpinConditional.right]
  linarith only [crossing hk u v]

/-- Integrate first over the interior, retaining the same full-volume
normalizing integral for all observables. -/
private lemma split_integral (hk : ∀ z, K (-z) = K z) (s : ℝ) {g : ℝ} (hg : 0 < g)
    (m : ℝ) (hd : Disjoint D E) (U : Spin → ℝ) (hu : Continuous U)
    {C : ℝ} (hb : ∀ σ, ‖U σ‖ ≤ C) :
    (∫ σ, U σ ∂(localLaw s g m (restriction K (D ∪ E)) 0).map (replace (D ∪ E) 0)) =
      (∫ u : Space D, Real.exp (logDensity s g m (restriction K D) 0 u) *
        ∫ v : Space E, Real.exp (logDensity s g m (restriction K E) (boundaryField K E u) v) *
          U (replace E (replace D 0 u) v)) /
      (∫ t, Real.exp (logDensity s g m (restriction K (D ∪ E)) 0 t)) := by
  let G (t : Space (D ∪ E)) := Real.exp (logDensity s g m (restriction K (D ∪ E)) 0 t) *
    U (replace (D ∪ E) 0 t)
  have hi : Integrable G :=
    (density_integrable s hg m (restriction K (D ∪ E)) 0).mul_bdd
      (hu.measurable.comp (replace_measurable _)).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have hj : Integrable (G ∘ SpinConditional.join hd)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((SpinConditional.join_preserving hd).integrable_comp_emb
      (SpinConditional.join hd).measurableEmbedding).mpr hi
  rw [integral_map (replace_measurable _).aemeasurable hu.aestronglyMeasurable,
    localLaw, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  congr 1
  rw [← (SpinConditional.join_preserving hd).integral_comp' G]
  change (∫ z, (G ∘ SpinConditional.join hd) z ∂MeasureTheory.volume.prod MeasureTheory.volume) = _
  rw [integral_prod _ hj]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Function.comp_apply, G, logDensity_join hk s g m hd, SpinConditional.replace_join hd,
    Real.exp_add, mul_assoc, integral_const_mul]

open private update_ratio from ConformalQFT.MeshSpecification

private lemma fiber_integral (K : Site → ℝ) (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ)
    (hd : Disjoint D E) (f : Spin →ᵇ ℝ) (u : Space D) :
    let σ := replace D 0 u
    let A := restriction K E
    let w := fun v => Real.exp (logDensity s g m A (boundaryField K E u) v)
    (∫ v, w v * update s g m E f (A, replace E σ v, exterior K (D ∪ E) E (replace E σ v))) =
      ∫ v, w v * f (replace E σ v) := by
  intro σ A w
  have he (v : Space E) :
      update s g m E f (A, replace E σ v, exterior K (D ∪ E) E (replace E σ v)) =
        update s g m E f (A, σ, boundaryField K E u) := by
    have hr (t : Space E) : replace E (replace E σ v) t = replace E σ t := by
      funext x
      by_cases hx : x ∈ E <;> simp [replace, hx]
    rw [show exterior K (D ∪ E) E (replace E σ v) = _ from exterior_replace K hd u v]
    simp only [update, hr]
  have hn : (∫ v, w v) ≠ 0 :=
    (integral_exp_pos (density_integrable s hg m A (boundaryField K E u))).ne'
  simp_rw [he]
  rw [integral_mul_const, update_ratio]
  exact mul_div_cancel₀ _ hn

private noncomputable def jointLaw (K : Site → ℝ) (s g m : ℝ) (V : Finset Site) :=
  (localLaw s g m (restriction K V) 0).map (replace V 0)

private lemma update_union (hk : ∀ z, K (-z) = K z) (s : ℝ) {g : ℝ} (hg : 0 < g)
    (m : ℝ) (hd : Disjoint D E) (f : Spin →ᵇ ℝ) :
    let P := jointLaw K s g m (D ∪ E)
    (∫ σ, update s g m E f (restriction K E, σ, exterior K (D ∪ E) E σ) ∂P) = ∫ σ, f σ ∂P := by
  intro P
  let U (σ : Spin) := update s g m E f (restriction K E, σ, exterior K (D ∪ E) E σ)
  have he : Continuous (exterior K (D ∪ E) E) :=
    continuous_pi fun _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_apply y)
  have hc : Continuous U := (continuous_update s hg m E f).comp
    (continuous_const.prodMk (continuous_id.prodMk he))
  have hb (σ : Spin) : ‖U σ‖ ≤ ‖f‖ := update_bound s hg m E f _
  change (∫ σ, U σ ∂P) = _
  unfold P jointLaw
  rw [split_integral hk s hg m hd U hc hb,
    split_integral hk s hg m hd _ f.continuous f.norm_coe_le_norm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact congrArg (_ * ·) (fiber_integral K s hg m hd f u)

theorem finite_update {K : Site → ℝ} (hk : ∀ z, K (-z) = K z) (s : ℝ) {g : ℝ} (hg : 0 < g)
    (m : ℝ) {E V : Finset Site} (h : E ⊆ V) (f : Spin →ᵇ ℝ) :
    let P := (localLaw s g m (restriction K V) 0).map (replace V 0)
    (∫ σ, update s g m E f (restriction K E, σ, exterior K V E σ) ∂P) = ∫ σ, f σ ∂P := by
  have hd : Disjoint (V \ E) E :=
    Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2
  simpa only [Finset.sdiff_union_of_subset h] using! update_union hk s hg m hd f

end ConformalQFT.Lattice.Mesh
