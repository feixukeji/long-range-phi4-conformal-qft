import ConformalQFT.SpinUniquenessCoincidence

/-! Transferring a two-copy sign comparison to an arbitrary Gibbs law.
Only bounded continuous tests on a fixed finite projection enter the
weak limit. -/

namespace ConformalQFT.Lattice.Uniqueness.Replica
open MeasureTheory Set Filter Topology Griffiths Spec
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000
variable {s g m K : ℝ} {π ρ : State} {D E : Finset Site}

def project (D : Finset Site) (π : State) : Measure (Space D) := π.map D.restrict

lemma proj_meas (D : Finset Site) : Measurable (fun σ : Spin => D.restrict σ) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

instance proj_prob (D : Finset Site) (π : State) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (project D π) :=
  Measure.isProbabilityMeasure_map (proj_meas D).aemeasurable

def joint (D : Finset Site) (π ρ : State) : Measure (PairSpace D) :=
  (project D π).prod (project D ρ)

instance joint_prob (D : Finset Site) (π ρ : State) [IsProbabilityMeasure π]
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (joint D π ρ) := by
  unfold joint
  infer_instance

def pairRead (h : D ⊆ E) (t : PairSpace E) := (readBlock h t.1,readBlock h t.2)

lemma read_continuous (h : D ⊆ E) : Continuous (pairRead h) :=
  ((read_cont h).comp continuous_fst).prodMk ((read_cont h).comp continuous_snd)

def W2 (s g m : ℝ) (b c : Space E) (t : PairSpace E) :=
  Real.exp (exponent s g m b t.1) * Real.exp (exponent s g m c t.2)

def Positive (s g m : ℝ) (F : PairSpace D → ℝ) :=
  ∀ (E : Finset Site) (h : D ⊆ E) (b c : Space E), (∀ i, |c i| ≤ b i) →
    ∀ t : PairSpace E, ∃ a, Good a (fun e => W2 s g m b c (mix e t) * F (pairRead h (mix e t)))

lemma finite_positive (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    {F : PairSpace D → ℝ} (hf : Continuous F) (hb : ∀ t, ‖F t‖ ≤ K) (hp : Positive s g m F)
    (h : D ⊆ E) {b c : Space E} (hc : ∀ i, |c i| ≤ b i) :
    0 ≤ ∫ y, ∫ x, F (x,readBlock h y) ∂blockLaw s g m h b ∂law s g m c := by
  let G := F ∘ pairRead h
  have hm : Continuous G := hf.comp (read_continuous h)
  have hi := (density_int hs hg m b).mul_prod (density_int hs hg m c)
  have hj : Integrable (fun t => W2 s g m b c t * G t) (volume.prod volume) :=
    hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun t => hb _)
  have hhaar : Measure.IsAddHaarMeasure (volume.prod volume : Measure (PairSpace E)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Space E)) (volume : Measure (Space E))
  have ht := integral_of_signs mix mix_twice hj (hp E h b c hc)
  rw [integral_prod_symm _ hj] at ht
  have he (y : Space E) : (∫ x, F (x,readBlock h y) ∂blockLaw s g m h b) =
      (∫ x, Real.exp (exponent s g m b x) * F (readBlock h x,readBlock h y)) / Z s g m b := by
    have hm' : Continuous (fun x => F (x,readBlock h y)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    rw [blockLaw, integral_map (read_cont h).measurable.aemeasurable
      hm'.aestronglyMeasurable,expect]
  have hu (x y : Space E) : W2 s g m b c (x,y) * G (x,y) =
      Real.exp (exponent s g m c y) *
        (Real.exp (exponent s g m b x) * F (readBlock h x,readBlock h y)) := by
    simp only [W2,G,pairRead,Function.comp_apply]; ring
  simp_rw [hu,integral_const_mul] at ht
  rw [expect]
  simp_rw [he,← mul_div_assoc,integral_div]
  exact div_nonneg (div_nonneg ht (Z_pos hs hg m b).le) (Z_pos hs hg m c).le

def sectionMean (F : PairSpace D → ℝ) (μ : Measure (Space D)) (y : Space D) :=
  ∫ x, F (x,y) ∂μ

lemma section_meas {F : PairSpace D → ℝ} (hf : Continuous F)
    (μ : Measure (Space D)) [IsProbabilityMeasure μ] : Measurable (sectionMean F μ) :=
  hf.stronglyMeasurable.integral_prod_left'.measurable

lemma section_bound {F : PairSpace D → ℝ} (hb : ∀ t, ‖F t‖ ≤ K)
    (μ : Measure (Space D)) [IsProbabilityMeasure μ] (y : Space D) :
    ‖sectionMean F μ y‖ ≤ K :=
  (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun _ => hb _)).trans (by simp)

lemma finite_exception (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hr : Gibbs s g m ρ)
    {F : PairSpace D → ℝ} (hf : Continuous F) (hb : ∀ t, ‖F t‖ ≤ K) (hp : Positive s g m F)
    (h : D ⊆ E) {b : Space E} {M : ℝ} (hc : Controls s M b) :
    -K * (∫ σ, rare M σ ∂ρ) ≤
      ∫ σ, sectionMean F (blockLaw s g m h b) (D.restrict σ) ∂ρ := by
  have := hr.1
  have := block_probability hs hg m h b
  let μ := blockLaw s g m h b
  let G (t : Space E) := sectionMean F μ (readBlock h t)
  have hm : Measurable G := (section_meas hf μ).comp (read_cont h).measurable
  have hi : Integrable (fun σ : Spin => G (E.restrict σ)) ρ :=
    Integrable.of_bound (hm.comp (proj_meas E)).aestronglyMeasurable K
      (ae_of_all _ fun _ => section_bound hb _ _)
  obtain ⟨hI,hE,_⟩ := cond_dlr hs hg hr E hm hi
  change _ ≤ ∫ σ, G (E.restrict σ) ∂ρ
  rw [← hE,← integral_const_mul]
  refine integral_mono ((rare_int M).const_mul (-K)) hI fun σ => ?_
  change -K * rare M σ ≤ cond s g m E G σ
  by_cases ha : σ ∈ envelope M
  · rw [rare,if_pos ha,mul_zero,cond,as_law]
    exact finite_positive hs hg hf hb hp h (hc σ ha)
  rw [rare,if_neg ha,mul_one,cond]
  have := specification_probability hs hg m 0 E σ
  have hh : ‖∫ t, G t ∂specification s g m 0 E σ‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun t =>
      section_bound hb μ (readBlock h t))).trans (by simp)
  rw [Real.norm_eq_abs] at hh
  exact (abs_le.mp hh).1

theorem positive (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hr : Gibbs s g m ρ) {F : PairSpace D → ℝ} (hf : Continuous F) (hb : ∀ t, ‖F t‖ ≤ K)
    (hpos : Positive s g m F) : 0 ≤ ∫ t, F t ∂joint D π ρ := by
  have hs' := basic_range hs
  have := hr.1
  have hp' := hp.gibbs hs' hg
  have := hp'.1
  obtain ⟨N,E,b,h,hN,hc,ho⟩ := envelopes hs hg hp D
  let μ (n : ℕ) := blockLaw s g m (h n) (b n)
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := block_probability hs' hg m _ _
  have ht : Tendsto (fun n => ∫ σ, sectionMean F (μ n) (D.restrict σ) ∂ρ)
      atTop (𝓝 (∫ σ, sectionMean F (project D π) (D.restrict σ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => ((section_meas hf (μ n)).comp (proj_meas D)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => section_bound hb (μ n) _)
      (ae_of_all _ fun σ => ?_)
    let f : Space D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => F (x,D.restrict σ)) (hf.comp (continuous_id.prodMk continuous_const)) K
      (fun _ => hb _)
    change Tendsto _ _ (𝓝 (∫ x, f x ∂π.map D.restrict))
    rw [integral_map (proj_meas D).aemeasurable f.continuous.aestronglyMeasurable]
    exact envelope_limit hs' hg hp' h ho f
  have hl := ((rare_zero hs hg hr).comp hN).const_mul (-K)
  rw [mul_zero] at hl
  have hi : Integrable F ((project D π).prod (project D ρ)) :=
    Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hb)
  rw [joint, integral_prod_symm _ hi]
  change 0 ≤ ∫ y, sectionMean F (project D π) y ∂ρ.map D.restrict
  rw [integral_map (proj_meas D).aemeasurable (section_meas hf _).aestronglyMeasurable]
  exact le_of_tendsto_of_tendsto hl ht (Eventually.of_forall fun n =>
    finite_exception hs' hg hr hf hb hpos (h n) (hc n))

end
end ConformalQFT.Lattice.Uniqueness.Replica
