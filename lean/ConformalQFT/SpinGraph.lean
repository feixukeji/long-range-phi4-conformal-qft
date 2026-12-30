import ConformalQFT.SpinTail
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Joint convergence of the spin configuration and its finite vector
of exterior fields, tested first by bounded Lipschitz functions. -/
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction NNReal
namespace ConformalQFT.Lattice.Spec
open Griffiths
noncomputable section
set_option maxHeartbeats 1500000

variable {s M : ℝ} {E : Finset Site} {π : State} [IsProbabilityMeasure π]

def graph (s h : ℝ) (E : Finset Site) (σ : Spin) := (σ,field s h E σ)

lemma measurable_graph (s h : ℝ) (E : Finset Site) : Measurable (graph s h E) :=
  measurable_id.prodMk (measurable_field s h E)

def joint (s h : ℝ) (E : Finset Site) (π : State) [IsProbabilityMeasure π] :
    ProbabilityMeasure (Spin × Space E) :=
  ⟨π.map (graph s h E), Measure.isProbabilityMeasure_map (measurable_graph s h E).aemeasurable⟩

def clip (s h : ℝ) (E D : Finset Site) (F : (Spin × Space E) →ᵇ ℝ) : Spin →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun σ => F (σ,truncated s h E D σ))
    (F.continuous.comp (continuous_id.prodMk (continuous_truncated s h E D)))
    ‖F‖ fun _ => F.norm_coe_le_norm _

lemma truncated_change (s h k : ℝ) (E D : Finset Site) (σ : Spin) :
    ‖truncated s h E D σ - truncated s k E D σ‖ ≤ ‖h-k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simp only [Pi.sub_apply,truncated,add_sub_add_right_eq_sub,le_refl]

section
local instance spinMetric : MetricSpace Spin := TopologicalSpace.metrizableSpaceMetric Spin

lemma integral_diff (hs : s ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    (hb : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (h k : ℝ) (D : Finset Site) (F : (Spin × Space E) →ᵇ ℝ)
    {L : ℝ≥0} (hl : LipschitzWith L F) :
    dist (∫ p, F p ∂(joint s h E π : Measure (Spin × Space E)))
         (∫ σ, clip s k E D F σ ∂π) ≤ L * (tail s M E D + ‖h-k‖) := by
  let G (σ) := F (graph s h E σ)
  let d (σ) := ‖field s h E σ - truncated s h E D σ‖
  have hi : Integrable G π := Integrable.of_bound
    (F.continuous.measurable.comp (measurable_graph s h E)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  obtain ⟨hd,hd'⟩ := truncate_in_mean hs hM hb h E D
  change Integrable d π at hd
  have hj := (clip s k E D F).integrable π
  change dist (∫ p, F p ∂π.map (graph s h E)) _ ≤ _
  rw [integral_map (measurable_graph s h E).aemeasurable F.continuous.aestronglyMeasurable,
    dist_eq_norm,← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi.sub hj).norm
    ((hd.add (integrable_const ‖h-k‖)).const_mul (L:ℝ)) ?_).trans ?_)
  · intro σ
    change ‖G σ - clip s k E D F σ‖ ≤ L * (d σ + ‖h-k‖)
    rw [← dist_eq_norm]
    refine (hl.dist_le_mul (graph s h E σ) (σ,truncated s k E D σ)).trans
      (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [Prod.dist_eq, graph,dist_self,max_eq_right dist_nonneg]
    refine (dist_triangle _ (truncated s h E D σ) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact add_le_add le_rfl (truncated_change s h k E D σ)
  · simp only [Pi.add_apply,integral_const_mul,integral_add hd (integrable_const _),
      integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hd' _) L.coe_nonneg

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → State} [∀ i, IsProbabilityMeasure (μ i)] {a : ι → ℝ} {k : ℝ}

theorem joint_limit (hs : s ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    (hb : ∀ᶠ i in l, ∀ z, Integrable (fun σ => σ z) (μ i) ∧ (∫ σ, ‖σ z‖ ∂μ i) ≤ M)
    (hb' : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (hw : StateLimit μ l π) (ha : Tendsto a l (𝓝 k)) (E : Finset Site) :
    Tendsto (fun i => joint s (a i) E (μ i)) l (𝓝 (joint s k E π)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f hf ⟨L,hL⟩
  let F : (Spin × Space E) →ᵇ ℝ := ⟨⟨f,hL.continuous⟩,hf⟩
  have hz : Tendsto (fun D => (L:ℝ) * tail s M E D) atTop (𝓝 0) := by
    simpa using (tail_zero s M E).const_mul (L:ℝ)
  have hx : Tendsto (fun i => (L:ℝ) * ‖a i-k‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ha).const_mul (L:ℝ)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₄ : 0 < ε / 4 := by positivity
  obtain ⟨D,hD⟩ := (hz.eventually_lt_const h₄).exists
  have hd := integral_diff hs hM hb' k k D F hL
  rw [sub_self,norm_zero,add_zero,dist_comm] at hd
  filter_upwards [hb,hx.eventually_lt_const h₄,
    Metric.tendsto_nhds.mp (hw.2 (clip s k E D F)) _ h₄] with i hi hi' hu
  have hv := integral_diff hs hM hi (a i) k D F hL
  rw [mul_add] at hv
  refine (dist_triangle4 _ (∫ σ, clip s k E D F σ ∂μ i)
      (∫ σ, clip s k E D F σ ∂π) _).trans_lt ?_
  change dist (∫ p, F p ∂(joint s (a i) E (μ i) : Measure _)) _ + _ +
    dist _ (∫ p, F p ∂(joint s k E π : Measure _)) < ε
  linarith

end

theorem expectation_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → State} [∀ i, IsProbabilityMeasure (μ i)] {a : ι → ℝ} {k g : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hM : 0 ≤ M)
    (hb : ∀ᶠ i in l, ∀ z, Integrable (fun σ => σ z) (μ i) ∧ (∫ σ, ‖σ z‖ ∂μ i) ≤ M)
    (hb' : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (hw : StateLimit μ l π) (ha : Tendsto a l (𝓝 k)) (m : ℝ)
    (E : Finset Site) (f : Spin →ᵇ ℝ) :
    Tendsto (fun i => ∫ σ, (∫ t, f (replace E σ t) ∂specification s g m (a i) E σ) ∂μ i)
      l (𝓝 (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m k E σ) ∂π)) := by
  let F : (Spin × Space E) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    _ (continuous_expectation hs hg m E f) _ (bound hs hg m E f)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (joint_limit hs hM hb hb' hw ha E) F
  have eq (P : State) [IsProbabilityMeasure P] (b : ℝ) :
      (∫ p, F p ∂(joint s b E P : Measure _)) =
        ∫ σ, (∫ t, f (replace E σ t) ∂specification s g m b E σ) ∂P := by
    change (∫ p, F p ∂P.map (graph s b E)) = _
    rw [integral_map (measurable_graph s b E).aemeasurable F.continuous.aestronglyMeasurable]
    simp_rw [as_law]
    rfl
  simp only [eq] at h
  exact h

end
end ConformalQFT.Lattice.Spec
