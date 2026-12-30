import ConformalQFT.Griffiths

/-! A finite-set specification with a variable exterior field. Lowering the
quadratic coefficient by one absorbs any locally bounded linear source. -/
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction
namespace ConformalQFT.Lattice
open Griffiths
noncomputable section
set_option maxHeartbeats 1300000

namespace Spec
variable {s g : ℝ} {E : Finset Site}

def field (s h : ℝ) (E : Finset Site) (σ : Spin) : Space E :=
  fun i => h + ∑' y, outside s E σ i.val y

def exponent (s g m : ℝ) (b t : Space E) :=
  logW s g m 0 t + ∑ i, t i * b i

def law (s g m : ℝ) (b : Space E) := (volume : Measure (Space E)).tilted (exponent s g m b)

lemma as_law (s g m h : ℝ) (E : Finset Site) (σ : Spin) :
    specification s g m h E σ = law s g m (field s h E σ) := by
  refine congrArg (Measure.tilted (volume : Measure (Space E))) (funext fun t => ?_)
  rw [exponent,← logW_eq]
  simp only [energy,field,Finset.sum_sub_distrib,outside,Pi.zero_apply,mul_zero,ite_self,
    tsum_zero,add_zero,sub_zero]
  ring

lemma measurable_field (s h : ℝ) (E : Finset Site) : Measurable (field s h E) := by
  refine measurable_pi_lambda _ fun i => measurable_const.add (Measurable.tsum fun y => ?_)
  by_cases hy : y ∈ E
  · simp only [outside,if_pos hy]; exact measurable_const
  · simp only [outside,if_neg hy]; exact measurable_const.mul (measurable_pi_apply y)

lemma replace_continuous (E : Finset Site) : Continuous (Function.uncurry (replace E)) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ E
  · simp only [Function.uncurry,replace,dif_pos hx]
    exact (continuous_apply _).comp continuous_snd
  · simp only [Function.uncurry,replace,dif_neg hx]
    exact (continuous_apply _).comp continuous_fst

lemma replace_right (E : Finset Site) (σ : Spin) : Continuous (replace E σ) :=
  (replace_continuous E).comp (continuous_const.prodMk continuous_id)

lemma exponent_continuous (s g m : ℝ) :
    Continuous (Function.uncurry (exponent s g m (E := E))) := by
  unfold Function.uncurry exponent logW single
  fun_prop

lemma exponent_bound (s g m R : ℝ) {b : Space E} (hb : ‖b‖ ≤ R) (t : Space E) :
    exponent s g m b t ≤ (∑ _ : E, (R^2 + variance s)) + logW s g (m-1) 0 t := by
  rw [exponent,logW,logW,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr := (norm_le_pi_norm b i).trans hb
  rw [Real.norm_eq_abs] at hr
  have hsq := sq_le_sq.mpr (hr.trans (le_abs_self _))
  unfold single A B
  nlinarith only [hsq,sq_nonneg (t i - b i),sq_nonneg (t i),sq_nonneg (b i)]

def majorant (s g m R : ℝ) (t : Space E) :=
  Real.exp (∑ _ : E, (R^2 + variance s)) * W s g (m-1) 0 t

lemma majorizes (s g m : ℝ) {R : ℝ} {b : Space E} (hb : ‖b‖ ≤ R) (t : Space E) :
    Real.exp (exponent s g m b t) ≤ majorant s g m R t := by
  rw [majorant,W,← Real.exp_add]
  exact Real.exp_le_exp.mpr (exponent_bound s g m R hb t)

lemma majorant_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m R : ℝ) :
    Integrable (majorant s g m R (E := E)) :=
  (weight_integrable hs hg (m-1) 0 E).const_mul _

lemma density_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b : Space E) :
    Integrable (fun t => Real.exp (exponent s g m b t)) := by
  have hc : Continuous (exponent s g m b) :=
    (exponent_continuous s g m).comp (continuous_const.prodMk continuous_id)
  refine (majorant_int hs hg m ‖b‖).mono' hc.rexp.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact majorizes s g m le_rfl t

lemma probability (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b : Space E) :
    IsProbabilityMeasure (law s g m b) := isProbabilityMeasure_tilted (density_int hs hg m b)

def expectation (s g m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ) (p : Spin × Space E) :=
  ∫ t, f (replace E p.1 t) ∂law s g m p.2

lemma integral_eq (s g m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ) (p : Spin × Space E) :
    expectation s g m E f p =
      (∫ t, Real.exp (exponent s g m p.2 t) * f (replace E p.1 t)) /
        (∫ t, Real.exp (exponent s g m p.2 t)) := by
  rw [expectation,law,integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div]

lemma continuous_numerator (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    (E : Finset Site) (f : Spin →ᵇ ℝ) :
    Continuous (fun p : Spin × Space E =>
      ∫ t, Real.exp (exponent s g m p.2 t) * f (replace E p.1 t)) := by
  have hc : Continuous (fun q : (Spin × Space E) × Space E =>
      Real.exp (exponent s g m q.1.2 q.2) * f (replace E q.1.1 q.2)) :=
    ((exponent_continuous s g m).comp ((continuous_snd.comp continuous_fst).prodMk
      continuous_snd)).rexp.mul (f.continuous.comp ((replace_continuous E).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let R := ‖p.2‖ + 1
  refine continuousAt_of_dominated
    (Eventually.of_forall fun q =>
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ ((majorant_int hs hg m R).mul_const ‖f‖) (ae_of_all _ fun t =>
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [(continuous_snd.norm.tendsto p).eventually_le_const
    (show ‖p.2‖ < R by unfold R; linarith)] with q hq
  refine ae_of_all _ fun t => ?_
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (majorizes s g m hq t) (f.norm_coe_le_norm _) (norm_nonneg _)
    ((Real.exp_pos _).le.trans (majorizes s g m hq t))

lemma continuous_expectation (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    (E : Finset Site) (f : Spin →ᵇ ℝ) : Continuous (expectation s g m E f) := by
  simp_rw [show expectation s g m E f = _ from funext (integral_eq s g m E f)]
  have hz := continuous_numerator hs hg m E 1
  simp only [show ∀ σ : Spin, (1 : Spin →ᵇ ℝ) σ = 1 from fun _ => rfl,mul_one] at hz
  exact (continuous_numerator hs hg m E f).div hz fun p =>
    (integral_exp_pos (density_int hs hg m p.2)).ne'

lemma bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    (E : Finset Site) (f : Spin →ᵇ ℝ) (p : Spin × Space E) :
    ‖expectation s g m E f p‖ ≤ ‖f‖ := by
  have := probability hs hg m p.2
  unfold expectation
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)).trans ?_
  simp

end Spec

theorem specification_probability {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (m h : ℝ) (E : Finset Site) (σ : Spin) :
    IsProbabilityMeasure (specification s g m h E σ) := by
  rw [Spec.as_law]
  exact Spec.probability hs hg m _

theorem specification_measurable (s g m h : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ) :
    Measurable (fun σ => ∫ t, f (replace E σ t) ∂specification s g m h E σ) := by
  have hm : Measurable (fun p : Spin × Space E =>
      Real.exp (Spec.exponent s g m (Spec.field s h E p.1) p.2)) :=
    ((Spec.exponent_continuous s g m).measurable.comp
      (((Spec.measurable_field s h E).comp measurable_fst).prodMk measurable_snd)).exp
  have hF := hm.mul (f.continuous.comp (Spec.replace_continuous E)).measurable
  simp_rw [Spec.as_law]
  change Measurable (fun σ => Spec.expectation s g m E f (σ,Spec.field s h E σ))
  simp_rw [Spec.integral_eq]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable.div
    hm.stronglyMeasurable.integral_prod_right'.measurable

end
end ConformalQFT.Lattice
