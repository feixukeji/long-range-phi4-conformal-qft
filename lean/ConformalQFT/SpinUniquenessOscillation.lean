import ConformalQFT.SpinUniquenessEnvelope
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Local convergence to the plus state and asymptotic independence from
any bounded exterior test, from saturated means and Holley's inequality. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinConditional
open scoped BoundedContinuousFunction NNReal Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {s g m δ K : ℝ} {π : State} {D E : Finset Site} {L : ℝ≥0}

def readBlock (h : D ⊆ E) (t : Space E) : Space D := fun i => t ⟨i.val,h i.property⟩

lemma read_cont (h : D ⊆ E) : Continuous (readBlock h) :=
  continuous_pi fun _ => continuous_apply _

def cylinder (D : Finset Site) (f : Space D →ᵇ ℝ) : Spin →ᵇ ℝ :=
  f.compContinuous ⟨D.restrict,continuous_pi fun _ => continuous_apply _⟩

lemma read_replace (h : D ⊆ E) (σ : Spin) (t : Space E) :
    D.restrict (replace E σ t) = readBlock h t := by
  funext i; exact dif_pos (h i.property)

def blockLaw (s g m : ℝ) (h : D ⊆ E) (b : Space E) :=
  (law s g m b).map (readBlock h)

lemma block_probability (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    (h : D ⊆ E) (b : Space E) : IsProbabilityMeasure (blockLaw s g m h b) := by
  have := probability hs hg m b
  exact Measure.isProbabilityMeasure_map (read_cont h).measurable.aemeasurable

lemma block_update (s g m : ℝ) (h : D ⊆ E) (σ : Spin) (f : Space D →ᵇ ℝ) :
    update s g m 0 E (cylinder D f) σ = ∫ x, f x ∂blockLaw s g m h (field s 0 E σ) := by
  rw [update,as_law,blockLaw,integral_map (read_cont h).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  exact congrArg f (read_replace h σ t)

lemma osc_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (h : D ⊆ E)
    {b c : Space E} (hc : c ≤ b) (f : Space D →ᵇ ℝ) (hf : LipschitzWith L f) :
    |(∫ x, f x ∂blockLaw s g m h c) - ∫ x, f x ∂blockLaw s g m h b| ≤
      L * ∑ i : D, (mean s g m b ⟨i.val,h i.property⟩ -
        mean s g m c ⟨i.val,h i.property⟩) := by
  let F := fun t => f (readBlock h t)
  let j (i : D) : E := ⟨i.val,h i.property⟩
  let A (t : Space E) := (L:ℝ) * ∑ i, t (j i)
  have hF : Continuous F := f.continuous.comp (read_cont h)
  have hA : Continuous A := continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_apply _)
  have hi (a : Space E) : Integrable F (law s g m a) := by
    have := probability hs hg m a
    exact Integrable.of_bound hF.aestronglyMeasurable ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hj (a : Space E) : Integrable A (law s g m a) :=
    (integrable_finsetSum _ fun i _ => coord_int hs hg m a (j i)).const_mul _
  have hdiff (x y : Space E) (hxy : x ≤ y) : |F y - F x| ≤ A y - A x := by
    rw [← Real.dist_eq]
    refine (hf.dist_le_mul _ _).trans ?_
    unfold A
    rw [← mul_sub,← Finset.sum_sub_distrib,dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg L)
    have hn (i : D) : 0 ≤ y (j i) - x (j i) := sub_nonneg.mpr (hxy _)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hn i)).mpr fun i => ?_
    change ‖y (j i) - x (j i)‖ ≤ _
    rw [Real.norm_of_nonneg (hn i)]
    exact Finset.single_le_sum (f := fun i => y (j i)-x (j i)) (fun _ _ => hn _) (Finset.mem_univ i)
  have ha : Monotone (fun t => A t + F t) := by
    intro x y hxy; dsimp only; linarith [(abs_le.mp (hdiff x y hxy)).1]
  have hb : Monotone (fun t => A t - F t) := by
    intro x y hxy; dsimp only; linarith [(abs_le.mp (hdiff x y hxy)).2]
  have h1 := compare_int hs hg hc (hA.measurable.add hF.measurable) ha
    ((hj c).add (hi c)) ((hj b).add (hi b))
  have h2 := compare_int hs hg hc (hA.measurable.sub hF.measurable) hb
    ((hj c).sub (hi c)) ((hj b).sub (hi b))
  rw [integral_add' (hj c) (hi c),integral_add' (hj b) (hi b)] at h1
  rw [integral_sub' (hj c) (hi c),integral_sub' (hj b) (hi b)] at h2
  have he (a : Space E) : (∫ t, A t ∂law s g m a) = L * ∑ i, mean s g m a (j i) := by
    unfold A
    rw [integral_const_mul,integral_finsetSum _ fun i _ => coord_int hs hg m _ (j i)]
    rfl
  have hf' (a : Space E) : (∫ x, f x ∂blockLaw s g m h a) = ∫ t, F t ∂law s g m a :=
    integral_map (read_cont h).measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hf',hf',Finset.sum_sub_distrib,mul_sub,← he,← he,abs_le]
  constructor <;> linarith

def osc (s g m : ℝ) (π : State) (h : D ⊆ E) (b : Space E) (f : Space D →ᵇ ℝ) :=
  ∫ σ, |update s g m 0 E (cylinder D f) σ - ∫ x, f x ∂blockLaw s g m h b| ∂π

lemma update_int [IsProbabilityMeasure π] (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ) :
    Integrable (update s g m 0 E f) π := by
  refine Integrable.of_bound (specification_measurable s g m 0 E f).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun σ => ?_)
  rw [update,as_law]
  exact Spec.bound hs hg m E f (σ,field s 0 E σ)

lemma osc_control [IsProbabilityMeasure π] (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (h : D ⊆ E) {b : Space E} (hc : Controls s K b)
    (he : ∀ i : D, ∃ e : Spin → ℝ, Integrable e π ∧ (∀ᵐ σ ∂π, 0 ≤ e σ) ∧
        (∫ σ, e σ ∂π) ≤ δ ∧ ∀ᵐ σ ∂π, mean s g m b ⟨i.val,h i.property⟩ -
          mean s g m (field s 0 E σ) ⟨i.val,h i.property⟩ ≤ e σ)
    (f : Space D →ᵇ ℝ) (hf : LipschitzWith L f) :
    osc s g m π h b f ≤ (L:ℝ) * (D.card * δ) + 2*‖f‖ * ∫ σ, rare K σ ∂π := by
  choose e hi hn ht hb using he
  have hi' : Integrable (fun σ => ∑ i, e i σ) π := integrable_finsetSum _ fun i _ => hi i
  have hu := update_int (π := π) hs hg m E (cylinder D f)
  let u := ∫ x, f x ∂blockLaw s g m h b
  refine (integral_mono_ae (hu.sub (integrable_const u)).abs
    ((hi'.const_mul (L:ℝ)).add ((rare_int K).const_mul (2*‖f‖))) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr hn,ae_all_iff.mpr hb] with σ hσ hσ'
    change |update s g m 0 E (cylinder D f) σ - u| ≤
      (L:ℝ) * (∑ i, e i σ) + 2*‖f‖ * rare K σ
    rw [block_update s g m h]
    by_cases ha : σ ∈ envelope K
    · have hle : field s 0 E σ ≤ b := fun j => (le_abs_self _).trans (hc σ ha j)
      refine (osc_bound hs hg m h hle f hf).trans
        (le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (rare_nn _ _)))
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hσ' _) (by positivity)
    have ht' (a : Space E) : |∫ x, f x ∂blockLaw s g m h a| ≤ ‖f‖ := by
      have := block_probability hs hg m h a
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := ‖f‖)
        (ae_of_all _ fun _ => f.norm_coe_le_norm _)).trans (by simp)
    rw [rare,if_neg ha,mul_one,two_mul]
    exact (abs_sub _ _).trans (le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hσ _))
      (add_le_add (ht' _) (ht' _)))
  rw [integral_add' (hi'.const_mul _) ((rare_int K).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ fun i _ => hi i]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i

theorem envelopes (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (D : Finset Site) :
    ∃ (K : ℕ → ℕ) (E : ℕ → Finset Site) (b : ∀ n, Space (E n)) (h : ∀ n, D ⊆ E n),
      Tendsto K atTop atTop ∧ (∀ n, Controls s (K n) (b n)) ∧
      ∀ (f : Space D →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
        Tendsto (fun n => osc s g m π (h n) (b n) f) atTop (𝓝 0) := by
  have := hp.choose_spec.2.1
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  choose K E b h hK _hb hc he using fun n => choose_envelope hs hg hp D
    (show 0 < δ n by unfold δ; positivity) n
  have ht : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  refine ⟨K,E,b,h,ht,hc,fun f L hf => ?_⟩
  have h1 := (rare_zero hs hg (hp.gibbs (basic_range hs) hg)).comp ht
  have h2 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((h2.const_mul (D.card:ℝ)).const_mul (L:ℝ)).add (h1.const_mul (2*‖f‖))
  simp only [mul_zero,add_zero] at hl
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => osc_control (basic_range hs) hg (h n) (hc n) (he n) f hf) hl

end
end ConformalQFT.Lattice.Uniqueness
