import ConformalQFT.SpinUniquenessFreeVariance

/-! Control of the exceptional exterior configurations in the plus
state. Only the first two conditional moments are used. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinStates SpinTemper SpinConditional
open scoped ProbabilityTheory BoundedContinuousFunction Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {s g m K M : ℝ} {π : State} {E : Finset Site}

def envelope (K : ℝ) : Set Spin := {σ | ∀ z, |σ z| ≤ K * w (3/8) z}

def rare (K : ℝ) (σ : Spin) := if σ ∈ envelope K then (0:ℝ) else 1

lemma rare_meas (K : ℝ) : Measurable (rare K) := by
  have he : MeasurableSet (envelope K) := by
    simp only [envelope,ofPred_forall]
    exact MeasurableSet.iInter fun z => measurableSet_le (measurable_pi_apply z).abs measurable_const
  exact Measurable.ite (p := fun σ => σ ∈ envelope K) he measurable_const measurable_const

lemma rare_nn (K : ℝ) (σ : Spin) : 0 ≤ rare K σ := by unfold rare; split <;> norm_num

lemma rare_int [IsProbabilityMeasure π] (K : ℝ) : Integrable (rare K) π := by
  refine Integrable.of_bound (rare_meas K).aestronglyMeasurable 1 (ae_of_all _ fun σ => ?_)
  unfold rare; split <;> simp

lemma rare_zero (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π) :
    Tendsto (fun K => ∫ σ, rare (K:ℕ) σ ∂π) atTop (𝓝 0) := by
  have := hp.1
  conv_rhs => rw [← integral_zero Spin ℝ (μ := π)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (rare_meas n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun σ => by unfold rare; split <;> simp) ?_
  filter_upwards [regular hs hg hp] with σ hσ
  obtain ⟨K,_,hK⟩ := hσ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with n hn
  exact (if_pos (show σ ∈ envelope n from fun z =>
    (hK z).trans (mul_le_mul_of_nonneg_right hn (w_pos _ _).le))).symm

def cond (s g m : ℝ) (E : Finset Site) (F : Space E → ℝ) (σ : Spin) :=
  ∫ t, F t ∂specification s g m 0 E σ

lemma cond_dlr (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    (E : Finset Site) {F : Space E → ℝ} (hf : Measurable F)
    (hi : Integrable (fun σ : Spin => F (E.restrict σ)) π) :
    Integrable (cond s g m E F) π ∧
      (∫ σ, cond s g m E F σ ∂π) = ∫ σ, F (E.restrict σ) ∂π ∧
      ∀ᵐ σ ∂π, Integrable F (specification s g m 0 E σ) := by
  have := hp.1
  let κ := resample s g m 0 E
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨specification_probability hs hg m 0 E⟩
  let R := Function.uncurry (replace E)
  have hm : Measurable R := (replace_continuous E).measurable
  have he : (π ⊗ₘ κ).map R = π := by
    ext A hA
    rw [Measure.map_apply hm hA,Measure.compProd_apply (hm hA)]
    exact ((hp.2.2 E).2 A hA).2.symm
  have hF : Measurable (fun σ : Spin => F (E.restrict σ)) :=
    hf.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  have hx (p : Spin × Space E) : E.restrict (R p) = p.2 := by
    funext i; exact dif_pos i.property
  have hj : Integrable (fun p : Spin × Space E => F p.2) (π ⊗ₘ κ) := by
    rw [← he,integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable] at hi
    simpa only [Function.comp_def,hx] using hi
  obtain ⟨ha,hb⟩ := (Measure.integrable_compProd_iff hj.1).mp hj
  have hc : StronglyMeasurable (cond s g m E F) :=
    StronglyMeasurable.integral_kernel (κ := κ) hf.stronglyMeasurable
  refine ⟨hb.mono' hc.aestronglyMeasurable (ae_of_all _ fun _ =>
    norm_integral_le_integral_norm _),?_,ha⟩
  have h := integral_map (μ := π ⊗ₘ κ) hm.aemeasurable hF.aestronglyMeasurable
  rw [he] at h
  simp only [hx] at h
  exact (Measure.integral_compProd hj).symm.trans h.symm

def Controls (s K : ℝ) (b : Space E) :=
  ∀ σ ∈ envelope K, ∀ j, |field s 0 E σ j| ≤ b j

def mag (π : State) := ∫ σ, σ 0 ∂π

lemma mag_at (ht : ∀ a, MeasurePreserving (shift a) π π) (x : Site) :
    (∫ σ, σ x ∂π) = mag π := by
  simpa only [pow_one,mag] using shift_power ht x 1

lemma mean_error (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    {b : Space E} (hb : 0 ≤ b) (hc : Controls s K b) (i : E) (hM : 0 < M) :
    ∃ e : Spin → ℝ, Integrable e π ∧ (∀ᵐ σ ∂π, 0 ≤ e σ) ∧
      (∫ σ, e σ ∂π) = mean s g m b i - mag π + M * (∫ σ, rare K σ ∂π) + localSq π / M ∧
      ∀ᵐ σ ∂π, mean s g m b i - mean s g m (field s 0 E σ) i ≤ e σ := by
  have hp' := hp.gibbs hs hg
  have := hp'.1
  have ht : ∀ a, MeasurePreserving (shift a) π π := plus_stationary hs hg hp
  have hA := plus_all hs hg hp
  have hi : Integrable (fun σ : Spin => σ i.val) π := by simpa using hA.power i.val 1
  have h₂ := hA.power i.val 2
  let F (t : Space E) := t i
  let G (t : Space E) := t i ^ 2
  obtain ⟨hiF,heF,hf⟩ := cond_dlr hs hg hp' E (F := F) (measurable_pi_apply _) hi
  obtain ⟨hiG,heG,hg'⟩ := cond_dlr hs hg hp' E (F := G) ((measurable_pi_apply _).pow_const 2) h₂
  let e (σ : Spin) := mean s g m b i - cond s g m E F σ +
    M * rare K σ + cond s g m E G σ / M
  have h1 := (integrable_const (mean s g m b i) (μ := π)).sub hiF
  have h2 := h1.add ((rare_int K).const_mul M)
  have hpos (σ : Spin) : 0 ≤ cond s g m E G σ / M :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) hM.le
  have he (σ : Spin) : cond s g m E F σ = mean s g m (field s 0 E σ) i := by
    rw [cond,as_law]; rfl
  refine ⟨e,h2.add (hiG.div_const _),?_,?_,ae_of_all _ fun σ => ?_⟩
  · filter_upwards [hf,hg'] with σ hσ hσ'
    unfold e
    by_cases ha : σ ∈ envelope K
    · rw [he]
      have ht' := mean_mono hs hg m (show field s 0 E σ ≤ b from
        fun j => (le_abs_self _).trans (hc σ ha j)) i
      exact add_nonneg (add_nonneg (sub_nonneg.mpr ht') (mul_nonneg hM.le (rare_nn ..))) (hpos σ)
    rw [rare,if_neg ha,mul_one]
    have := specification_probability hs hg m 0 E σ
    have hu : cond s g m E F σ ≤ M + cond s g m E G σ / M := by
      unfold cond
      have h := integral_mono hσ ((integrable_const M).add (hσ'.div_const M)) (fun t => by
        change t i ≤ M + (t i)^2 / M
        rw [← sub_le_iff_le_add',le_div_iff₀ hM]
        nlinarith [sq_nonneg (M - t i)])
      rw [integral_add' (integrable_const _) (hσ'.div_const M),integral_const,probReal_univ,
        one_smul,integral_div] at h
      exact h
    linarith only [hu,mean_nn hs hg m hb i]
  · change (∫ σ, (fun σ => mean s g m b i - cond s g m E F σ + M * rare K σ) σ +
      cond s g m E G σ / M ∂π) = _
    simp only [Pi.add_def,Pi.sub_def] at h1 h2
    change (∫ σ, mean s g m b i - cond s g m E F σ + M * rare K σ +
      cond s g m E G σ / M ∂π) = _
    rw [integral_add h2 (hiG.div_const _),integral_add h1 ((rare_int K).const_mul M),
      integral_sub (integrable_const _) hiF,integral_const,probReal_univ,one_smul,integral_div,
      integral_const_mul,heF,heG]
    change mean s g m b i - (∫ σ, σ i.val ∂π) + M * _ + (∫ σ, σ i.val ^ 2 ∂π) / M = _
    rw [mag_at ht,shift_power ht i.val 2]; rfl
  · unfold e
    rw [he]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hM.le (rare_nn ..)))
      (le_add_of_nonneg_right (hpos σ))

end
end ConformalQFT.Lattice.Uniqueness
