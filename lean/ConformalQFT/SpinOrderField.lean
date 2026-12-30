import ConformalQFT.SpinOrderHolley

/-! Stochastic monotonicity in a uniform external field, including negative
fields, and comparison of free and plus limits. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology Griffiths
open scoped BoundedContinuousFunction

namespace SpinOrder

private lemma rearrange (u v x y : ℝ) :
    u*x + v*y ≤ min u v * min x y + max u v * max x y := by
  rcases le_total u v with h | h <;> rcases le_total x y with h' | h'
  · rw [min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
  · rw [min_eq_left h, max_eq_right h, min_eq_right h', max_eq_left h']
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  · rw [min_eq_right h, max_eq_left h, min_eq_left h', max_eq_right h']
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  · rw [min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h', add_comm]

private lemma single_order (s g m : ℝ) {h h' : ℝ} (hle : h ≤ h') (u v : ℝ) :
    single s g m h u + single s g m h' v ≤
      single s g m h (min u v) + single s g m h' (max u v) := by
  rcases le_total u v with hu | hu
  · rw [min_eq_left hu, max_eq_right hu]
  · rw [min_eq_right hu, max_eq_left hu]
    unfold single
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hu)]

/-- Every ferromagnetic pair term satisfies the sorting inequality. The
single-site terms cancel apart from the ordered external fields. -/
lemma weight_order {s h h' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hle : h ≤ h') (g m : ℝ)
    {E : Finset Site} (x y : Space E) :
    W s g m h x * W s g m h' y ≤ W s g m h (x ⊓ y) * W s g m h' (x ⊔ y) := by
  simp only [W, ← Real.exp_add, Real.exp_le_exp, logW, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_add_add_comm, add_add_add_comm (∑ j, J s i j * (x ⊓ y) i * (x ⊓ y) j),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (single_order s g m hle _ _)
  simp only [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rearrange _ _ _ _) (J_nonneg hs i j)

lemma law_integral (s g m h : ℝ) (E : Finset Site) {f : Spin → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂finiteLaw s g m h E) =
      (∫ t : Space E, W s g m h t * f (replace E 0 t)) / partition s g m h E := by
  rw [finiteLaw, integral_map (replace_measurable E).aemeasurable hf.aestronglyMeasurable,
    free_density, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div, W, partition]

end SpinOrder

/-- Increasing the field increases the expectation of every bounded
measurable increasing function of the configuration. -/
theorem field_order {s g m h h' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hle : h ≤ h')
    (E : Finset Site) (f : Spin → ℝ) (hf : Measurable f) (hm : Monotone f)
    (hb : ∃ C, ∀ σ, |f σ| ≤ C) :
    (∫ σ, f σ ∂finiteLaw s g m h E) ≤ ∫ σ, f σ ∂finiteLaw s g m h' E := by
  rw [SpinOrder.law_integral _ _ _ _ _ hf, SpinOrder.law_integral _ _ _ _ _ hf,
    div_le_div_iff₀ (partition_pos hs hg m h E) (partition_pos hs hg m h' E)]
  refine SpinOrder.compare (W s g m h) (W s g m h') (f ∘ replace E 0)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (weight_integrable hs hg _ _ E) (weight_integrable hs hg _ _ E)
    (SpinOrder.weight_order hs hle g m) (hf.comp (replace_measurable E)) ?_ ?_
  · intro x y hxy
    apply hm
    intro z
    by_cases hz : z ∈ E
    · simpa only [replace, dif_pos hz] using hxy ⟨z, hz⟩
    · simp [replace, hz]
  · obtain ⟨C, hc⟩ := hb
    exact ⟨C, fun t => hc _⟩

namespace SpinOrder
variable {s g m : ℝ} {π π' : State}

def Ordered (π π' : State) : Prop :=
  ∀ f : Spin →ᵇ ℝ, Monotone f → (∫ σ, f σ ∂π) ≤ ∫ σ, f σ ∂π'

lemma free_plus (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hp : Free s g m π) (hp' : Plus s g m π') : Ordered π π' := by
  obtain ⟨u, hu, hl⟩ := hp'
  intro f hm
  refine ge_of_tendsto (hl.2 f) ?_
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  refine le_of_tendsto_of_tendsto (hp.2 f) ((hu h hh).2 f) (Eventually.of_forall fun n => ?_)
  exact field_order hs hg (le_of_lt hh) (cube n) f f.continuous.measurable hm
    ⟨‖f‖, fun σ => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm σ)⟩

private lemma finite_zero (s g m : ℝ) (E : Finset Site) :
    (∫ σ, σ 0 ∂finiteLaw s g m 0 E) = 0 := by
  have hw (t : Space E) : W s g m 0 (-t) = W s g m 0 t := by
    simp [W, logW, single, (show Even 4 from ⟨2, rfl⟩).neg_pow]
  have hr (t : Space E) : replace E 0 (-t) 0 = -replace E 0 t 0 := by
    by_cases hz : (0 : Site) ∈ E <;> simp [replace, hz]
  have h := integral_neg_eq_self (fun t : Space E => W s g m 0 t * replace E 0 t 0) volume
  simp only [hw, hr, mul_neg, integral_neg] at h
  rw [law_integral _ _ _ _ _ (measurable_pi_apply (0 : Site)), show
      (∫ t : Space E, W s g m 0 t * replace E 0 t 0) = 0 by linarith, zero_div]

open private mean_bound from ConformalQFT.SpinBound in
lemma free_mean (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Free s g m π) :
    Integrable (fun σ => σ 0) π ∧ (∫ σ, σ 0 ∂π) = 0 := by
  obtain ⟨C, hc⟩ := mean_bound hs hg m
  have hi := SecondBound.of_limit hp (continuous_apply (0 : Site))
    (Eventually.of_forall fun n => hc 0 (by simp) (cube n))
  have hl := field_mean_limit hs hg (h := 0) (by simp) hp
  simp_rw [finite_zero] at hl
  exact ⟨hi.integrable (continuous_apply _), tendsto_nhds_unique hl tendsto_const_nhds⟩

end SpinOrder
end ConformalQFT.Lattice
