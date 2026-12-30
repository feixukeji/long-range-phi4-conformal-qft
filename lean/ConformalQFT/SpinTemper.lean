import ConformalQFT.SpinTemperCover

/-! Temperedness from stationarity and a single second moment. A finite
maximal inequality replaces the multiparameter ergodic theorem. -/

namespace ConformalQFT.Lattice

open MeasureTheory Set Filter Topology

namespace SpinTemper

noncomputable section

def shift (a : Site) (σ : Spin) : Spin := fun z => σ (z+a)

def bad (c : ℝ) (R : ℕ) : Set Spin :=
  {σ | ∃ n : ℕ, n ≤ R ∧ c * (ball n).card < ∑ z ∈ ball n, (σ z)^2}

lemma bad_measurable (c : ℝ) (R : ℕ) : MeasurableSet (bad c R) := by
  have he : bad c R = ⋃ n : ℕ, ⋃ _ : n ≤ R,
      {σ : Spin | c * (ball n).card < ∑ z ∈ ball n, (σ z)^2} := by
    ext σ
    simp [bad]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun z _ =>
      (measurable_pi_apply z).pow_const 2)

lemma bad_mono (c : ℝ) : Monotone (bad c) := by
  rintro r R hr σ ⟨n, hn, h⟩
  exact ⟨n, hn.trans hr, h⟩

lemma count_bound {c : ℝ} (hc : 0 ≤ c) (R : ℕ) (σ : Spin) :
    c * (∑ x ∈ cube R, (shift x ⁻¹' bad c R).indicator (1 : Spin → ℝ) σ) ≤
      729 * ∑ z ∈ cube (2*R), (σ z)^2 := by
  classical
  let B := (cube R).filter fun x => σ ∈ shift x ⁻¹' bad c R
  have he : (∑ x ∈ cube R, (shift x ⁻¹' bad c R).indicator (1 : Spin → ℝ) σ) = B.card := by
    simp only [Set.indicator, Pi.one_apply, Finset.sum_boole, B]
  rw [he]
  have hb (x : Site) (hx : x ∈ B) :
      ∃ n : ℕ, n ≤ R ∧ c * (ball n).card < ∑ z ∈ ball n, (σ (z+x))^2 :=
    (Finset.mem_filter.mp hx).2
  choose! r hr hmass using hb
  refine packing (fun z => (σ z)^2) (fun _ => sq_nonneg _) hc r B (cube (2*R))
    (fun x hx => around_subset (Finset.mem_filter.mp hx).1 (hr x hx)) ?_
  intro x hx
  rw [around_sum]
  exact (hmass x hx).le

variable {π : State} [IsProbabilityMeasure π]

lemma weak_bound
    (hs : ∀ a : Site, MeasurePreserving (shift a) π π)
    (hi : Integrable (fun σ => (σ 0)^2) π) {c : ℝ} (hc : 0 ≤ c) (R : ℕ) :
    c * π.real (bad c R) ≤ 5832 * ∫ σ, (σ 0)^2 ∂π := by
  have hm (x : Site) : MeasurableSet (shift x ⁻¹' bad c R) :=
    (hs x).measurable (bad_measurable c R)
  have hi' (x : Site) : Integrable (fun σ => (σ x)^2) π := by
    simpa only [Function.comp_def, shift, zero_add] using ((hs x).integrable_comp hi.1).mpr hi
  have he (x : Site) : (∫ σ, (σ x)^2 ∂π) = ∫ σ, (σ 0)^2 ∂π := by
    have h := integral_map (μ := π) (hs x).measurable.aemeasurable
      (f := fun σ : Spin => (σ 0)^2) (by rw [(hs x).map_eq]; exact hi.1)
    rw [(hs x).map_eq] at h
    simpa only [shift, zero_add] using h.symm
  have hj (x : Site) : Integrable ((shift x ⁻¹' bad c R).indicator (1 : Spin → ℝ)) π :=
    (integrable_const (1:ℝ)).indicator (hm x)
  have hp (x : Site) :
      (∫ σ, (shift x ⁻¹' bad c R).indicator (1 : Spin → ℝ) σ ∂π) = π.real (bad c R) := by
    rw [integral_indicator_one (hm x), measureReal_def,
      (hs x).measure_preimage (bad_measurable c R).nullMeasurableSet]
    rfl
  have h := integral_mono
    ((integrable_finsetSum (cube R) fun x _ => hj x).const_mul c)
    ((integrable_finsetSum (cube (2*R)) fun x _ => hi' x).const_mul 729)
    (count_bound hc R)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (fun x _ => hj x),
    integral_finsetSum _ (fun x _ => hi' x)] at h
  simp only [hp, he, Finset.sum_const, nsmul_eq_mul] at h
  have hcard : ((cube (2*R)).card : ℝ) ≤ 8 * (cube R).card := by exact_mod_cast cube_double R
  have hpos : 0 < ((cube R).card : ℝ) := by rw [card_cube]; positivity
  have hsum := mul_le_mul_of_nonneg_right hcard (integral_nonneg (μ := π)
    (f := fun σ => (σ 0)^2) fun _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h, hsum]

lemma maximal_bound
    (hs : ∀ a : Site, MeasurePreserving (shift a) π π)
    (hi : Integrable (fun σ => (σ 0)^2) π) {c : ℝ} (hc : 0 ≤ c) :
    c * π.real (⋃ R, bad c R) ≤ 5832 * ∫ σ, (σ 0)^2 ∂π := by
  have ht : Tendsto (fun R => π.real (bad c R)) atTop (𝓝 (π.real (⋃ R, bad c R))) :=
    (ENNReal.tendsto_toReal (measure_ne_top π _)).comp
      (tendsto_measure_iUnion_atTop (μ := π) (bad_mono c))
  exact le_of_tendsto (ht.const_mul c) (Eventually.of_forall (weak_bound hs hi hc))

end
end SpinTemper

open SpinTemper

theorem stationary_tempered {π : State} [IsProbabilityMeasure π]
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hi : Integrable (fun σ => (σ 0)^2) π) :
    ∀ᵐ σ ∂π, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card := by
  let S := {σ : Spin | ¬∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card}
  rw [ae_iff]
  change π S = 0
  refine (measureReal_eq_zero_iff (measure_ne_top π S)).mp ?_
  by_contra h
  have hpos : 0 < π.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  let K := 5832 * ∫ σ, (σ 0)^2 ∂π
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  let c := K / π.real S + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have hsub : S ⊆ ⋃ R, bad c R := by
    intro σ hσ
    by_contra hn
    refine hσ ⟨c, fun n _ => le_of_not_gt fun ht => hn ?_⟩
    exact mem_iUnion.mpr ⟨n, n, le_rfl, ht⟩
  have he : c * π.real S ≤ K :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc).trans (maximal_bound hs hi hc)
  rw [show c = K / π.real S + 1 from rfl, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at he
  linarith

theorem gibbs_of_stationary {s g m : ℝ} {π : State} [IsProbabilityMeasure π]
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hi : Integrable (fun σ => (σ 0)^2) π)
    (hd : ∀ E : Finset Site,
      (∀ᵐ σ ∂π, (∀ x ∈ E, Summable (outside s E σ x)) ∧ IsProbabilityMeasure (specification s g m 0 E σ)) ∧
      ∀ A : Set Spin, MeasurableSet A →
        let p := fun σ => specification s g m 0 E σ (replace E σ ⁻¹' A)
        AEMeasurable p π ∧ π A = ∫⁻ σ, p σ ∂π) : Gibbs s g m π := by
  refine ⟨inferInstance, ⟨fun E => ?_, stationary_tempered hs hi⟩, hd⟩
  let proj := fun σ : Spin => fun x : E => σ x.val
  have hp : Measurable proj := measurable_pi_lambda _ fun x => measurable_pi_apply _
  refine Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_
  rw [Measure.map_apply hp hA, ((hd E).2 _ (hp hA)).2]
  have hz (σ : Spin) : specification s g m 0 E σ (replace E σ ⁻¹' (proj ⁻¹' A)) = 0 := by
    have he : proj ∘ replace E σ = id := by
      funext t x
      simp [proj, replace, x.property]
    rw [← preimage_comp, he, preimage_id, specification]
    exact tilted_absolutelyContinuous _ _ hnull
  simp only [hz, lintegral_zero]

end ConformalQFT.Lattice
