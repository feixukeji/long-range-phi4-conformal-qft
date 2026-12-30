import ConformalQFT.MeshInteraction
import ConformalQFT.SpinStates

/-! The signed and zero-padded implementations have identical local
observables once the testing set is inside the box. Stationarity gives
an exponential bound from the two single-site Laplace transforms. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 SpinCompact SpinStates
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000

variable {s g m : ℝ} {N : ℕ → ℕ} {π : State}

lemma twisted_reversal (s g m : ℝ) (n : ℕ) :
    (twistedLaw s g m n).map Neg.neg = twistedLaw s g m n := by
  have he (x : Coordinates n) : action s g m n (-x) = action s g m n x := by
    have hu (r : ℝ) : potential s g m (-r) = potential s g m r := by
      unfold potential wick4 wick2
      ring
    simp only [action,quadratic,Pi.neg_apply,neg_mul,mul_neg,neg_neg,hu]
  have h := Measure.measurePreserving_neg (MeasureTheory.volume : Measure (Coordinates n))
  have ht := Flow.FC.UV.tilted_push MeasureTheory.volume h.measurable
    (action_continuous s g m n).measurable
  rw [h.map_eq,show action s g m n ∘ Neg.neg = action s g m n from funext he] at ht
  exact ht.symm

lemma signed_reversal {n : ℕ} (ho : Odd n) (s g m : ℝ) :
    (signedLaw s g m ho).map Neg.neg = signedLaw s g m ho := by
  have he : Neg.neg ∘ extend ho = extend ho ∘ Neg.neg := by
    ext x z
    simp [extend]
  have hm := (extend_continuous ho).measurable
  rw [signedLaw,Measure.map_map measurable_neg hm,he,
    ← Measure.map_map hm measurable_neg,twisted_reversal]

lemma invariant_limit {μ : ℕ → State} (hw : StateLimit μ atTop π)
    {T : Spin → Spin} (ht : Continuous T) (he : ∀ n, (μ n).map T = μ n) :
    MeasurePreserving T π π := by
  have := hw.1
  have := Measure.isProbabilityMeasure_map (μ := π) ht.measurable.aemeasurable
  refine ⟨ht.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map ht.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (hw.2 (f.compContinuous ⟨T,ht⟩)) ((hw.2 f).congr fun n => ?_)
  exact (congrArg (fun P => ∫ σ, f σ ∂P) (he n).symm).trans
    (integral_map ht.measurable.aemeasurable f.continuous.aestronglyMeasurable)

lemma cube_exhaust (ht : Tendsto N atTop atTop) (E : Finset Site) :
    ∀ᶠ n in atTop, E ⊆ cube (N n/2) := by
  refine (show Tendsto (fun n => N n/2) atTop atTop from ?_).eventually (eventually_subset E)
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (k*2))] with i hi using by omega

lemma signed_padded_local {n : ℕ} (ho : Odd n) (s g m : ℝ) {E : Finset Site}
    (he : E ⊆ cube (n/2)) (f : Spin → ℝ) (hf : Measurable f)
    (hlocal : ∀ σ τ : Spin, (∀ i ∈ E, σ i = τ i) → f σ = f τ) :
    (∫ σ, f σ ∂signedLaw s g m ho) = ∫ σ, f σ ∂paddedLaw s g m n := by
  rw [signedLaw,paddedLaw,integral_map (extend_continuous ho).measurable.aemeasurable
    hf.aestronglyMeasurable,integral_map (Spec.replace_right _ _).measurable.aemeasurable
    hf.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => hlocal _ _ fun i hi => ?_)
  rw [replace,dif_pos (he hi)]
  exact extend_self ho x ⟨i,he hi⟩

lemma signed_single_exp {n : ℕ} (ho : Odd n) (s : ℝ) (hg : 0 < g) (m b : ℝ) :
    Integrable (fun σ => Real.exp (b * σ 0)) (signedLaw s g m ho) := by
  refine (signed_exp ho s hg m |b| 0).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← abs_mul]
  exact Real.exp_le_exp.mpr (le_abs_self _)

lemma origin_linear (b : ℝ) (σ : Spin) :
    linear (I := ({0} : Finset Site)) (fun _ => b) σ = b * σ 0 := by
  rw [linear,Finset.sum_coe_sort ({0} : Finset Site) (fun i => b * σ i),
    Finset.sum_singleton]

theorem signed_bound (hN : ∀ n, Odd (N n)) (hg : 0 < g)
    (hl : ∀ (E : Finset Site) (a : E → ℝ), ∃ r : ℝ, Tendsto
      (fun n => ∫ σ, Real.exp (linear a σ) ∂signedLaw s g m (hN n)) atTop (𝓝 r))
    (b : ℝ) : ∃ C > (0:ℝ), ∀ᶠ n in atTop, ExpBound (signedLaw s g m (hN n)) b C := by
  obtain ⟨r,hr⟩ := hl {0} (fun _ => b)
  obtain ⟨t,ht⟩ := hl {0} (fun _ => -b)
  simp only [origin_linear] at hr ht
  refine ⟨|r+t|+1,by positivity,?_⟩
  filter_upwards [(hr.add ht).eventually_le_const
    ((le_abs_self _).trans_lt (lt_add_one _))] with n hn
  intro z
  refine ⟨signed_exp (hN n) s hg m b z,?_⟩
  rw [signed_equal (hN n) s g m (fun x => Real.exp (b*|x|)) (by fun_prop) z]
  have hi := signed_single_exp (hN n) s hg m b
  have hj := signed_single_exp (hN n) s hg m (-b)
  refine le_trans ?_ hn
  rw [← integral_add hi hj]
  refine integral_mono (signed_exp (hN n) s hg m b 0) (hi.add hj) fun σ => ?_
  rcases le_total 0 (σ 0) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem padded_limit (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop) (hg : 0 < g)
    (hw : StateLimit (fun n => signedLaw s g m (hN n)) atTop π)
    (hb : ∀ b, ∃ C > (0:ℝ), ∀ᶠ n in atTop, ExpBound (signedLaw s g m (hN n)) b C) :
    StateLimit (fun n => paddedLaw s g m (N n)) atTop π := by
  have := hw.1
  let μ (n) := paddedLaw s g m (N n)
  have hp : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n) :=
    Eventually.of_forall fun n => padded_probability (hN n) s hg m
  have hq : ∀ᶠ n in atTop, IsProbabilityMeasure (signedLaw s g m (hN n)) :=
    Eventually.of_forall fun n => signed_probability (hN n) s hg m
  have hb' (b) : ∃ C > (0:ℝ), ∀ᶠ n in atTop, ExpBound (μ n) b C := by
    obtain ⟨C,_,hc⟩ := hb b
    exact ⟨_,zero_lt_one.trans_le (le_max_left ..),
      hc.mono fun n h => padded_exp_bound (hN n) hg h⟩
  have hi (b x) : Integrable (fun σ => Real.exp (b * |σ x|)) π := by
    obtain ⟨_,_,hc⟩ := hb b
    exact (limit_exp hw hq hc x).1
  obtain ⟨_,_,hu⟩ := hb 1
  have hm (l : ℕ) (x : Fin l → Site) : Tendsto (fun n => ∫ σ, ∏ i, σ (x i) ∂μ n)
      atTop (𝓝 (∫ σ, ∏ i, σ (x i) ∂π)) := by
    refine (limit_monomial hw hq hu x).2.congr' ?_
    filter_upwards [cube_exhaust ht (Finset.univ.image x)] with n hn
    exact signed_padded_local (hN n) _ _ _ hn _ (monomial_continuous x).measurable
      fun σ τ h => Finset.prod_congr rfl fun i hi => h _ (Finset.mem_image_of_mem x hi)
  obtain ⟨P,hP,hbP,hP'⟩ := state_of_moments μ hp hb' (fun l x => ⟨_,hm l x⟩)
  have := hP.1
  have he : P = π := by
    refine state_moments_ext ?_ fun l x => tendsto_nhds_unique (hP' l x).2 (hm l x)
    intro Q hQ b x
    rcases mem_insert_iff.mp hQ with rfl|h
    · exact ((hbP b).choose_spec.2 x).1
    rw [mem_singleton_iff.mp h]
    exact hi b x
  exact he ▸ hP

end
end ConformalQFT.Lattice.Mesh
