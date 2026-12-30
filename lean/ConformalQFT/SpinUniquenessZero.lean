import ConformalQFT.SpinUniquenessAverage

/-! Uniqueness among all tempered Gibbs measures at zero spontaneous
magnetization. Tests of finitely many coordinates are compared with
one and the same deterministic positive envelope. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology SpinCompact
open scoped BoundedContinuousFunction ProbabilityTheory
namespace Uniqueness
open Griffiths Spec SpinConditional
open private SpinOrder.lin SpinOrder.lin_cont from ConformalQFT.SpinOrder
noncomputable section
set_option maxHeartbeats 1600000
variable {s g m δ : ℝ} {π ρ : State} {D E : Finset Site}

lemma dlr_integral (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    (E : Finset Site) (f : Spin →ᵇ ℝ) :
    (∫ σ, update s g m 0 E f σ ∂π) = ∫ σ, f σ ∂π := by
  have := hp.1
  let K := resample s g m 0 E
  have : ProbabilityTheory.IsMarkovKernel K := ⟨specification_probability hs hg m 0 E⟩
  let R := Function.uncurry (replace E)
  have hm : Measurable R := (replace_continuous E).measurable
  have he : (π ⊗ₘ K).map R = π := by
    ext A hA
    rw [Measure.map_apply hm hA,Measure.compProd_apply (hm hA)]
    exact ((hp.2.2 E).2 A hA).2.symm
  have hi : Integrable (fun p => f (R p)) (π ⊗ₘ K) :=
    Integrable.of_bound (f.continuous.measurable.comp hm).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hh := integral_map (μ := π ⊗ₘ K) hm.aemeasurable f.continuous.aestronglyMeasurable
  rw [he, Measure.integral_compProd hi] at hh
  exact hh.symm

private lemma oscillation (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    {b c : Space E} (hc : ∀ i, |c i| ≤ b i)
    {F L : Space E → ℝ} (hF : Measurable F) (hL : Measurable L)
    (hi : ∀ u, Integrable F (law s g m u)) (hj : ∀ u, Integrable L (law s g m u))
    (hl : ∀ t, L (-t) = -L t)
    (hd : ∀ x y, x ≤ y → |F y - F x| ≤ L y - L x) :
    |(∫ t, F t ∂law s g m c) - ∫ t, F t ∂law s g m b| ≤ 2 * ∫ t, L t ∂law s g m b := by
  have hcb : c ≤ b := fun i => (le_abs_self _).trans (hc i)
  have hbc : -b ≤ c := fun i => (abs_le.mp (hc i)).1
  have ha : Monotone (fun t => L t + F t) := by
    intro x y hxy
    dsimp only
    linarith [(abs_le.mp (hd x y hxy)).1]
  have hb : Monotone (fun t => L t - F t) := by
    intro x y hxy
    dsimp only
    linarith [(abs_le.mp (hd x y hxy)).2]
  have hm : Monotone L := fun x y hxy =>
    sub_nonneg.mp ((abs_nonneg _).trans (hd x y hxy))
  have h1 := compare_int hs hg hcb (hL.add hF) ha ((hj c).add (hi c)) ((hj b).add (hi b))
  have h2 := compare_int hs hg hcb (hL.sub hF) hb ((hj c).sub (hi c)) ((hj b).sub (hi b))
  have h3 := compare_int hs hg hbc hL hm (hj _) (hj _)
  rw [negate] at h3
  simp only [hl, integral_neg] at h3
  rw [integral_add' (hj c) (hi c),integral_add' (hj b) (hi b)] at h1
  rw [integral_sub' (hj c) (hi c),integral_sub' (hj b) (hi b)] at h2
  rw [abs_le]
  constructor <;> linarith

private lemma test_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    {b c : Space E} (hc : ∀ i, |c i| ≤ b i)
    (a : D → ℝ) (j : D → E) (hδ : ∀ i, mean s g m b (j i) < δ)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ t, |f t| ≤ 1) (hd : ∀ t u, |f t - f u| ≤ |t-u|) :
    |(∫ t, f (∑ i, a i * t (j i)) ∂law s g m c) -
      ∫ t, f (∑ i, a i * t (j i)) ∂law s g m b| ≤ 2 * (∑ i, |a i|) * δ := by
  let L (t : Space E) := ∑ i, |a i| * t (j i)
  let F (t : Space E) := f (∑ i, a i * t (j i))
  have hF : Continuous F := hf.comp (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_apply _))
  have hL : Continuous L := continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)
  have hi (u : Space E) : Integrable F (law s g m u) := by
    have := probability hs hg m u
    exact Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun _ =>
      (Real.norm_eq_abs _).trans_le (hb _))
  have hj (u : Space E) (i : D) := (coord_int hs hg m u (j i)).const_mul |a i|
  have hli (u : Space E) : Integrable L (law s g m u) := integrable_finsetSum _ fun i _ => hj u i
  refine (oscillation hs hg m hc hF.measurable hL.measurable hi hli
    (fun t => by simp [L, Finset.sum_neg_distrib]) ?_).trans ?_
  · intro x y hxy
    refine (hd _ _).trans ?_
    unfold L
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hxy _))]
  · unfold L
    rw [integral_finsetSum _ fun i _ => hj b i, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hδ i).le (abs_nonneg _)

private lemma test_eq (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hz : (∫ σ, σ 0 ∂π) = 0) (hr : Gibbs s g m ρ)
    (a : D → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ t, |f t| ≤ 1) (hd : ∀ t u, |f t - f u| ≤ |t-u|) :
    (∫ σ, f (SpinOrder.lin a σ) ∂ρ) = ∫ σ, f (SpinOrder.lin a σ) ∂π := by
  let δ (n : ℕ) : ℝ := 1 / (n+1:ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose E b hD h using fun n : ℕ => good_volume hs hg hp hz (Nat.cast_nonneg n)
    (show 0 < δ n by unfold δ; positivity) D
  let j (n : ℕ) (i : D) : E n := ⟨i.val,hD n i.property⟩
  let F : Spin →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun σ => f (SpinOrder.lin a σ)) (hf.comp (SpinOrder.lin_cont a)) 1
    (fun _ => (Real.norm_eq_abs _).trans_le (hb _))
  let v (n : ℕ) := ∫ t, f (∑ i, a i * t (j n i)) ∂law s g m (b n)
  let U (n : ℕ) := update s g m 0 (E n) F
  have hv (n : ℕ) : ‖v n‖ ≤ 1 := by
    have := probability (basic_range hs) hg m (b n)
    exact (norm_integral_le_of_norm_le_const (C := 1)
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _))).trans (by simp)
  have hm (n : ℕ) : Measurable (U n) := specification_measurable s g m 0 (E n) F
  have hU (n : ℕ) (σ : Spin) : ‖U n σ‖ ≤ ‖F‖ := by
    unfold U update
    rw [as_law]
    exact Spec.bound (basic_range hs) hg m (E n) F (σ, field s 0 (E n) σ)
  have lim (μ : State) (hμ : Gibbs s g m μ) :
      Tendsto (fun n => (∫ σ, F σ ∂μ) - v n) atTop (𝓝 0) := by
    have := hμ.1
    have he (n : ℕ) : (∫ σ, F σ ∂μ) - v n = ∫ σ, U n σ - v n ∂μ := by
      rw [integral_sub (Integrable.of_bound (hm n).aestronglyMeasurable ‖F‖
        (ae_of_all _ (hU n))) (integrable_const _), integral_const,probReal_univ,one_smul]
      rw [← dlr_integral (basic_range hs) hg hμ (E n) F]
    simp_rw [he]
    conv_rhs => rw [← integral_zero Spin ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖+1)
      (fun n => ((hm n).sub measurable_const).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun σ => (norm_sub_le _ _).trans (add_le_add (hU n σ) (hv n))) ?_
    filter_upwards [regular hs hg hμ] with σ hσ
    obtain ⟨K,_,hK⟩ := hσ
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (show Tendsto (fun n => 2 * (∑ i, |a i|) * δ n) atTop (𝓝 0) by
        simpa using hδ.const_mul (2 * ∑ i, |a i|))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with n hn
    have hc := (h n).2.2 σ (fun z => (hK z).trans (mul_le_mul_of_nonneg_right hn (w_pos _ _).le))
    have heq (t : Space (E n)) : F (replace (E n) σ t) = f (∑ i, a i * t (j n i)) := by
      change f (∑ i, a i * replace (E n) σ t i.val) = _
      exact congrArg f (Finset.sum_congr rfl fun i _ => by rw [replace,dif_pos (hD n i.property)])
    change ‖U n σ - v n‖ ≤ _
    rw [Real.norm_eq_abs]
    unfold U update
    simp_rw [as_law,heq]
    exact test_bound (basic_range hs) hg hc a (j n) (h n).2.1 f hf hb hd
  have ht := (lim ρ hr).sub (lim π (hp.gibbs (basic_range hs) hg))
  simp only [sub_sub_sub_cancel_right,sub_self] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

private lemma char_eq (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hz : (∫ σ, σ 0 ∂π) = 0) (hr : Gibbs s g m ρ) (a : D → ℝ) :
    (∫ σ, Complex.exp (SpinOrder.lin a σ * Complex.I) ∂ρ) =
      ∫ σ, Complex.exp (SpinOrder.lin a σ * Complex.I) ∂π := by
  have := hr.1
  have := hp.choose_spec.2.1
  have hi (μ : State) [IsProbabilityMeasure μ] :
      Integrable (fun σ => Complex.exp (SpinOrder.lin a σ * Complex.I)) μ := by
    have hf := ((Complex.continuous_ofReal.comp (SpinOrder.lin_cont a)).mul
      (continuous_const (y := Complex.I))).cexp
    exact (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  apply Complex.ext
  · have he := integral_re (hi ρ)
    have he' := integral_re (hi π)
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at he he'
    exact he.symm.trans ((test_eq hs hg hp hz hr a Real.cos Real.continuous_cos
      Real.abs_cos_le_one Real.abs_cos_sub_cos_le).trans he')
  · have he := integral_im (hi ρ)
    have he' := integral_im (hi π)
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at he he'
    exact he.symm.trans ((test_eq hs hg hp hz hr a Real.sin Real.continuous_sin
      Real.abs_sin_le_one Real.abs_sin_sub_sin_le).trans he')

theorem eq_of_zero (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hz : (∫ σ, σ 0 ∂π) = 0) (hr : Gibbs s g m ρ) : ρ = π := by
  classical
  have := hr.1
  have := hp.choose_spec.2.1
  refine IsProjectiveLimit.unique (P := fun I => π.map I.restrict) ?_ (fun _ => rfl)
  intro I
  change ρ.map I.restrict = π.map I.restrict
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let a (i : I) := L (Pi.single i 1)
  have hL (σ : Spin) : L (I.restrict σ) = SpinOrder.lin a σ := by
    have he : I.restrict σ = ∑ i : I, σ i.val • (Pi.single i 1 : I → ℝ) := by
      funext i
      simp [Finset.restrict, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [he,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hi : Measurable (fun σ : Spin => I.restrict σ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  rw [charFunDual_apply,charFunDual_apply,integral_map hi.aemeasurable (by fun_prop),
    integral_map hi.aemeasurable (by fun_prop)]
  simp only [hL]
  exact char_eq hs hg hp hz hr a

end
end Uniqueness

theorem unique_of_not_magnetized {s g m : ℝ} (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hm : ¬ Magnetized s g m) {π ρ : State} (hp : Gibbs s g m π) (hr : Gibbs s g m ρ) :
    ρ = π := by
  have hs' := Uniqueness.basic_range hs
  obtain ⟨P,hP⟩ := plus_exists hs' hg m
  have hz := le_antisymm (le_of_not_gt fun ht => hm ⟨P,hP,plus_moment hs' hg hP,ht⟩)
    (hP.mean_nonneg hs' hg)
  exact (Uniqueness.eq_of_zero hs hg hP hz hr).trans (Uniqueness.eq_of_zero hs hg hP hz hp).symm

end ConformalQFT.Lattice
