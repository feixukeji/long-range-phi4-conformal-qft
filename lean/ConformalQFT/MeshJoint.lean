import ConformalQFT.MeshRows
import ConformalQFT.SpinGraph
import ConformalQFT.SpinStatesVolume

/-! Joint convergence of the internal precision, spin configuration and
external field. The same finite sum of row errors controls the internal
matrix and the contribution of the images to the external field. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Filter Topology Griffiths
open scoped BoundedContinuousFunction NNReal

noncomputable def internal (s : ℝ) (N : ℕ) (E : Finset Site) : Matrix E E ℝ :=
  Matrix.of fun i j => precision s N (i.val-j.val)

noncomputable def external (s : ℝ) (N : ℕ) (E : Finset Site) (σ : Spin) : Space E :=
  fun i => ∑ y ∈ cube (N/2) \ E, -precision s N (i.val-y) * σ y

noncomputable def limiting (s : ℝ) (E : Finset Site) : Matrix E E ℝ :=
  Matrix.of fun i j => kinetic s (i.val-j.val)

lemma continuous_external (s : ℝ) (N : ℕ) (E : Finset Site) : Continuous (external s N E) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun y _ => ?_
  exact continuous_const.mul (continuous_apply y)

private noncomputable def rowError (s : ℝ) (N : ℕ) (E : Finset Site) :=
  ∑ i : E, imageMass s N i.val

private lemma matrix_error (s : ℝ) {N : ℕ} {E : Finset Site} (hE : E ⊆ cube (N/2)) :
    dist (fun i j => limiting s E i j) (fun i j => internal s N E i j) ≤ rowError s N E := by
  have hp (i : E) : 0 ≤ imageMass s N i.val := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [dist_comm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hp i)).mpr fun i => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : E => imageMass s N j.val)
    (fun j _ => hp j) (Finset.mem_univ i))
  refine (pi_norm_le_iff_of_nonneg (hp i)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y => |precision s N (i.val-y) - kinetic s (i.val-y)|)
    (fun _ _ => abs_nonneg _) (hE j.property)

private lemma truncated_eq (s : ℝ) (E D : Finset Site) (σ : Spin) (i : E) :
    Spec.truncated s 0 E D σ i = ∑ y ∈ D \ E, -kinetic s (i.val-y) * σ y := by
  rw [Spec.truncated, zero_add]
  calc
    _ = ∑ y ∈ D \ E, outside s E σ i.val y := by
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun y hy hy' => ?_
      have hm : y ∈ E := by
        by_contra h
        exact hy' (Finset.mem_sdiff.mpr ⟨hy, h⟩)
      rw [outside, if_pos hm]
    _ = _ := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hm := (Finset.mem_sdiff.mp hy).2
      have hn : i.val - y ≠ 0 := sub_ne_zero.mpr fun h => hm (h ▸ i.property)
      rw [outside, if_neg hm, coupling, if_neg hn]

/-- The box may omit some internal sites. The comparison uses only columns
outside `E`, where the coupling is the negative of the kinetic kernel. -/
private lemma external_error {M : ℝ} {P : State}
    (hb : ∀ z, Integrable (fun σ => σ z) P ∧ (∫ σ, ‖σ z‖ ∂P) ≤ M)
    (s : ℝ) (N : ℕ) (E : Finset Site) :
    ∃ d : Spin → ℝ, Integrable d P ∧ (∫ σ, d σ ∂P) ≤ rowError s N E * M ∧
      ∀ σ, ‖Spec.truncated s 0 E (cube (N/2)) σ - external s N E σ‖ ≤ d σ := by
  let c (i : E) (y : Site) := |precision s N (i.val-y) - kinetic s (i.val-y)|
  let b (i : E) (σ : Spin) := ∑ y ∈ cube (N/2), c i y * ‖σ y‖
  have hc (i : E) (y : Site) : 0 ≤ c i y := abs_nonneg _
  have hi (i : E) : Integrable (b i) P :=
    integrable_finsetSum _ fun y _ => (hb y).1.norm.const_mul _
  refine ⟨fun σ => ∑ i : E, b i σ, integrable_finsetSum _ fun i _ => hi i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => hi i, rowError, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold b imageMass
    rw [integral_finsetSum _ fun y _ => (hb y).1.norm.const_mul (c i y), Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb y).2 (hc i y)
  · intro σ
    have hp (i : E) (y : Site) := mul_nonneg (hc i y) (norm_nonneg (σ y))
    have hn (i : E) : 0 ≤ b i σ := Finset.sum_nonneg fun y _ => hp i y
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hn i)).mpr fun i => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => b j σ) (fun j _ => hn j)
      (Finset.mem_univ i))
    rw [Pi.sub_apply, truncated_eq, external, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := E))
        (fun y _ _ => hp i y)))
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← sub_mul, neg_sub_neg, norm_mul, Real.norm_eq_abs]

/-- Transfer weak convergence through a perturbation with a vanishing
integrable distance bound, allowing the input measure to vary. -/
private lemma transfer {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {π : State} [IsProbabilityMeasure π] {μ : ℕ → State} [∀ n, IsProbabilityMeasure (μ n)]
    (u : ℕ → Spin → X) (v : Spin → X) (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (hw : ∀ F : X →ᵇ ℝ, Tendsto (fun n => ∫ σ, F (v σ) ∂μ n) atTop (𝓝 (∫ σ, F (v σ) ∂π)))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, ∃ d : Spin → ℝ, Integrable d (μ n) ∧ (∫ σ, d σ ∂μ n) ≤ a n ∧
      ∀ σ, dist (v σ) (u n σ) ≤ d σ)
    (f : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ σ, f (u n σ) ∂μ n) atTop (𝓝 (∫ σ, f (v σ) ∂π)) := by
  let law (P : State) [IsProbabilityMeasure P] (g : Spin → X) (hg : Measurable g) :
      ProbabilityMeasure X := ⟨P.map g, Measure.isProbabilityMeasure_map hg.aemeasurable⟩
  have he (P : State) [IsProbabilityMeasure P] (g : Spin → X) (hg : Measurable g) (F : X →ᵇ ℝ) :
      (∫ x, F x ∂(law P g hg : Measure X)) = ∫ σ, F (g σ) ∂P :=
    integral_map hg.aemeasurable F.continuous.aestronglyMeasurable
  suffices h : Tendsto (fun n => law (μ n) (u n) (hu n)) atTop (𝓝 (law π v hv)) by
    simpa only [he] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro g hg ⟨L, hL⟩
  let F : X →ᵇ ℝ := ⟨⟨g, hL.continuous⟩, hg⟩
  change Tendsto (fun n => ∫ x, F x ∂(law (μ n) (u n) (hu n) : Measure X)) atTop
    (𝓝 (∫ x, F x ∂(law π v hv : Measure X)))
  simp only [he]
  have ha' : Tendsto (fun n => (L:ℝ) * a n) atTop (𝓝 0) := by
    simpa using ha.const_mul (L:ℝ)
  refine (hw F).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ha')
  filter_upwards [hd] with n hn
  obtain ⟨d, hi, hb, hp⟩ := hn
  have hj (w : Spin → X) (hm : Measurable w) : Integrable (fun σ => F (w σ)) (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp hm).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  rw [dist_eq_norm, ← integral_sub (hj v hv) (hj (u n) (hu n))]
  refine (norm_integral_le_of_norm_le (hi.const_mul (L:ℝ)) (ae_of_all _ fun σ => ?_)).trans ?_
  · rw [← dist_eq_norm]
    exact (hL.dist_le_mul (v σ) (u n σ)).trans (mul_le_mul_of_nonneg_left (hp σ) L.coe_nonneg)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb L.coe_nonneg

-- Use the product metric on matrix entries, with the usual matrix topology.
private abbrev Parameters (E : Finset Site) := (E → E → ℝ) × Spin × Space E

theorem joint_law_limit {s M : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    {N : ℕ → ℕ} (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop)
    {π : State} [IsProbabilityMeasure π] {μ : ℕ → State} [∀ n, IsProbabilityMeasure (μ n)]
    (hb : ∀ᶠ n in atTop, ∀ z, Integrable (fun σ => σ z) (μ n) ∧ (∫ σ, ‖σ z‖ ∂μ n) ≤ M)
    (hb' : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (hw : StateLimit μ atTop π) (E : Finset Site)
    (f : (Matrix E E ℝ × Spin × Space E) →ᵇ ℝ) :
    Tendsto (fun n => ∫ σ, f (internal s (N n) E, σ, external s (N n) E σ) ∂μ n) atTop
      (𝓝 (∫ σ, f (limiting s E, σ, Spec.field s 0 E σ) ∂π)) := by
  let _ : MetricSpace Spin := TopologicalSpace.metrizableSpaceMetric Spin
  let u (n : ℕ) (σ : Spin) : Parameters E := (internal s (N n) E, σ, external s (N n) E σ)
  let v (σ : Spin) : Parameters E := (limiting s E, Spec.graph s 0 E σ)
  have hu (n : ℕ) : Measurable (u n) :=
    measurable_const.prodMk (measurable_id.prodMk (continuous_external s (N n) E).measurable)
  have hv : Measurable v := measurable_const.prodMk (Spec.measurable_graph s 0 E)
  have hc : Tendsto (fun n => cube (N n/2)) atTop atTop :=
    (tendsto_atTop.2 SpinStates.eventually_subset).comp
      ((Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).comp ht)
  have hr : Tendsto (fun n => rowError s (N n) E) atTop (𝓝 0) := by
    simpa only [rowError, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset E) (fun i _ => imageMass_limit hs i.val hN ht)
  have ha : Tendsto (fun n => rowError s (N n) E +
      (Spec.tail s M E (cube (N n/2)) + rowError s (N n) E * M)) atTop (𝓝 0) := by
    simpa using hr.add (((Spec.tail_zero s M E).comp hc).add (hr.mul_const M))
  refine transfer (π := π) (μ := μ) u v hu hv ?_ ha ?_ f
  · intro F
    let G : (Spin × Space E) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => F (limiting s E, t)) (F.continuous.comp (continuous_const.prodMk continuous_id))
      ‖F‖ fun _ => F.norm_coe_le_norm _
    have hj := Spec.joint_limit hs hM hb hb' hw (tendsto_const_nhds (x := (0:ℝ))) E
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hj G
    have he (P : State) [IsProbabilityMeasure P] :
        (∫ t, G t ∂(Spec.joint s 0 E P : Measure _)) = ∫ σ, F (v σ) ∂P :=
      integral_map (Spec.measurable_graph s 0 E).aemeasurable G.continuous.aestronglyMeasurable
    simp only [he] at h
    exact h
  · filter_upwards [hb, hc.eventually (eventually_ge_atTop E)] with n hn hE
    obtain ⟨d, hd, hd', hdiff⟩ := external_error hn s (N n) E
    let t (σ : Spin) := ‖Spec.field s 0 E σ - Spec.truncated s 0 E (cube (N n/2)) σ‖
    obtain ⟨hi, hi'⟩ := Spec.truncate_in_mean hs hM hn 0 E (cube (N n/2))
    change Integrable t (μ n) at hi
    have hid : Integrable (fun σ => t σ + d σ) (μ n) := hi.add hd
    let r := rowError s (N n) E
    refine ⟨fun σ => r + (t σ + d σ), (integrable_const r).add hid, ?_, fun σ => ?_⟩
    · rw [integral_add (integrable_const r) hid, integral_add hi hd,
        integral_const, probReal_univ, one_smul]
      exact add_le_add le_rfl (add_le_add hi' hd')
    · have hm := matrix_error s (N := N n) (E := E) hE
      have he : dist (Spec.field s 0 E σ) (external s (N n) E σ) ≤ t σ + d σ := by
        rw [dist_eq_norm]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (Spec.truncated s 0 E (cube (N n/2)) σ)
          _).trans (add_le_add le_rfl (hdiff σ))
      simp only [v, u, Spec.graph, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact max_le (hm.trans (le_add_of_nonneg_right (dist_nonneg.trans he)))
        (he.trans (le_add_of_nonneg_left (dist_nonneg.trans hm)))

end ConformalQFT.Lattice.Mesh
