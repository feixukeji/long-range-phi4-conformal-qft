import ConformalQFT.SpinUniquenessOscillation

/-! The deterministic envelope converges weakly on each fixed projection.
The same estimate bounds correlations with any bounded exterior test. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinConditional
open scoped BoundedContinuousFunction NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {s g m : ℝ} {π : State} {D E : Finset Site} {L : ℝ≥0}

lemma osc_integral (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    (h : D ⊆ E) (b : Space E) (f : Space D →ᵇ ℝ) :
    |(∫ σ, f (D.restrict σ) ∂π) - ∫ x, f x ∂blockLaw s g m h b| ≤ osc s g m π h b f := by
  have := hp.1
  let F := cylinder D f
  let c := ∫ x, f x ∂blockLaw s g m h b
  have hu := update_int (π := π) hs hg m E F
  have ht := norm_integral_le_integral_norm
    (μ := π) (fun σ => update s g m 0 E F σ - c)
  rw [integral_sub hu (integrable_const _),dlr_integral hs hg hp, integral_const,probReal_univ,
    one_smul] at ht
  simp only [Real.norm_eq_abs] at ht
  exact ht

lemma envelope_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    {E : ℕ → Finset Site} {b : ∀ n, Space (E n)} (h : ∀ n, D ⊆ E n)
    (ho : ∀ (f : Space D →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
        Tendsto (fun n => osc s g m π (h n) (b n) f) atTop (𝓝 0)) (f : Space D →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂blockLaw s g m (h n) (b n))
      atTop (𝓝 (∫ σ, f (D.restrict σ) ∂π)) := by
  have := hp.1
  have hm : Measurable (fun σ : Spin => D.restrict σ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  let P : ProbabilityMeasure (Space D) :=
    ⟨π.map D.restrict,Measure.isProbabilityMeasure_map hm.aemeasurable⟩
  let Q (n : ℕ) : ProbabilityMeasure (Space D) :=
    ⟨blockLaw s g m (h n) (b n),block_probability hs hg m _ _⟩
  have ht : Tendsto Q atTop (𝓝 P) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
    rintro φ hg' ⟨L,hL⟩
    let G : Space D →ᵇ ℝ := ⟨⟨φ,hL.continuous⟩,hg'⟩
    change Tendsto (fun n => ∫ x, G x ∂blockLaw s g m (h n) (b n))
      atTop (𝓝 (∫ x, G x ∂π.map D.restrict))
    rw [integral_map hm.aemeasurable G.continuous.aestronglyMeasurable]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(ho G L hL).eventually_lt_const hε] with n hn
    rw [dist_comm,Real.dist_eq]
    exact (osc_integral hs hg hp (h n) (b n) G).trans_lt hn
  have ht' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  change Tendsto _ _ (𝓝 (∫ x, f x ∂π.map D.restrict)) at ht'
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable] at ht'
  exact ht'

lemma exterior_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    (h : D ⊆ E) (b : Space E) (f : Space D →ᵇ ℝ) (G : Spin →ᵇ ℝ)
    (he : ∀ σ t, G (replace E σ t) = G σ) {A : ℝ} (_ha : 0 ≤ A) (hb : ∀ σ, |G σ| ≤ A) :
    (∫ σ, f (D.restrict σ) * G σ ∂π) ≤
      (∫ σ, f (D.restrict σ) ∂π) * (∫ σ, G σ ∂π) + 2*A * osc s g m π h b f := by
  have := hp.1
  let F := cylinder D f
  let U := update s g m 0 E F
  let c := ∫ x, f x ∂blockLaw s g m h b
  have hu := update_int (π := π) hs hg m E F
  have hi : Integrable (fun σ => U σ * G σ) π :=
    hu.mul_bdd G.continuous.aestronglyMeasurable (ae_of_all _ fun _ => G.norm_coe_le_norm _)
  have heq : (∫ σ, f (D.restrict σ) * G σ ∂π) = ∫ σ, U σ * G σ ∂π := by
    change (∫ σ, (F*G) σ ∂π) = _
    rw [← dlr_integral hs hg hp E]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [update,BoundedContinuousFunction.mul_apply,he,integral_mul_const,U]
  have hj := ((hu.sub (integrable_const c)).abs).const_mul A
  have hl : (∫ σ, U σ * G σ ∂π) ≤ c * (∫ σ, G σ ∂π) + A * osc s g m π h b f := by
    have ht := integral_mono hi (((G.integrable π).const_mul c).add hj) (fun σ => by
      change U σ * G σ ≤ c * G σ + A * |U σ - c|
      have hh := mul_le_mul_of_nonneg_left (hb σ) (abs_nonneg (U σ - c))
      have hh' := le_abs_self ((U σ-c) * G σ)
      rw [abs_mul] at hh'
      linarith)
    rw [integral_add' ((G.integrable π).const_mul c) hj,integral_const_mul,integral_const_mul] at ht
    exact ht
  have hm : |∫ σ, G σ ∂π| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := A) (ae_of_all _ fun σ =>
      (Real.norm_eq_abs _).trans_le (hb σ))).trans (by simp)
  have hk := mul_le_mul (osc_integral hs hg hp h b f) hm (abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  rw [← abs_mul] at hk
  rw [heq]
  unfold c at hl
  linarith only [hl,(abs_le.mp hk).1]

lemma plus_exterior (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (D : Finset Site) (f : Space D →ᵇ ℝ) (hf : LipschitzWith L f)
    {A ε : ℝ} (ha : 0 ≤ A) (hε : 0 < ε) :
    ∃ E : Finset Site, ∀ G : Spin →ᵇ ℝ, (∀ σ t, G (replace E σ t) = G σ) →
      (∀ σ, |G σ| ≤ A) → (∫ σ, f (D.restrict σ) * G σ ∂π) ≤
        (∫ σ, f (D.restrict σ) ∂π) * (∫ σ, G σ ∂π) + ε := by
  obtain ⟨K,E,b,h,_,_,hl⟩ := envelopes hs hg hp D
  have ht := (hl f L hf).const_mul (2*A)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_le_const hε).exists
  exact ⟨E n,fun G he hb =>
    (exterior_bound (basic_range hs) hg (hp.gibbs (basic_range hs) hg) (h n) (b n)
      f G he ha hb).trans (add_le_add_right hn _)⟩

end
end ConformalQFT.Lattice.Uniqueness
