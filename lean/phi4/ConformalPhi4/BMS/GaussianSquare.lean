import ConformalPhi4.GaussField
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Independence.Integration

/-! 附录 A 的有限维高斯平方指数矩。上界只用二次型上界和迹，
允许协方差退化，也允许零维空间。 -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal InnerProductSpace NNReal
namespace ConformalPhi4.BMS.GaussianSquare
open Flow.FC
noncomputable section

private lemma standard {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (a * t ^ 2)) ∂gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (4*a)) := by
  let f := fun t : ℝ => ENNReal.ofReal (Real.exp (1/4 * t^2))
  have hm : Measurable f := by unfold f; fun_prop
  have hb : (∫⁻ t, f t ∂gaussianReal 0 1) ≤ 2 := gauss_sq le_rfl
  have he : 0 ≤ 1 - 4*a := by linarith
  have hp : 0 ≤ 4*a := by positivity
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (4*a) * f t + ENNReal.ofReal (1-4*a) ∂gaussianReal 0 1 := by
      refine lintegral_mono fun t => ?_
      have h := convexOn_exp.2 (Set.mem_univ (1/4 * t^2)) (Set.mem_univ 0)
        hp he (by ring)
      simp only [smul_eq_mul,Real.exp_zero,mul_one,mul_zero,add_zero] at h
      rw [show 4*a*(1/4*t^2) = a*t^2 by ring] at h
      unfold f
      rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_add (by positivity) he]
      exact ENNReal.ofReal_le_ofReal h
    _ ≤ ENNReal.ofReal (4*a) * 2 + ENNReal.ofReal (1-4*a) := by
      rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
        lintegral_const,measure_univ,mul_one]
      gcongr
    _ ≤ _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_add (by positivity) he]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (4*a)])

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem scalar {Y : Ω → ℝ} (hm : Measurable Y) (hg : HasGaussianLaw Y P)
    (hz : ∫ ω, Y ω ∂P = 0) {a : ℝ} (ha : 0 ≤ a) (hb : a * Var[Y;P] ≤ 1/4) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * Y ω ^ 2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (4 * (a * Var[Y;P]))) := by
  let v := Var[Y;P]
  have hv : 0 ≤ v := variance_nonneg _ _
  have hmap : P.map Y = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [hg.map_eq_gaussianReal,hz,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq ((Real.coe_toNNReal v hv).trans (Real.sq_sqrt hv).symm)
  let f := fun t : ℝ => ENNReal.ofReal (Real.exp (a*t^2))
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ ω, f (Y ω) ∂P) ≤ _
  rw [← lintegral_map hf hm,hmap,lintegral_map hf (by fun_prop)]
  simp only [f,mul_pow,Real.sq_sqrt hv,← mul_assoc a v]
  exact standard (mul_nonneg ha hv) hb

set_option maxHeartbeats 800000 in
theorem finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E} (hm : Measurable X) (hg : HasGaussianLaw X P)
    (hz : ∀ v, ∫ ω, ⟪v, X ω⟫_ℝ ∂P = 0) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ v : E, ‖v‖ = 1 → a * (∫ ω, ⟪v, X ω⟫_ℝ ^ 2 ∂P) ≤ 1/4) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * ‖X ω‖ ^ 2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (4 * (a * ∫ ω, ‖X ω‖ ^ 2 ∂P))) := by
  let μ := P.map X
  have hμ : MemLp id 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr hg.memLp_two
  let n := Module.finrank ℝ E
  have hs := (isPositive_covarianceOperator (μ := μ)).isSymmetric
  let e := hs.eigenvectorBasis (n := n) rfl
  let Y (i : Fin n) (ω : Ω) := ⟪e i, X ω⟫_ℝ
  have hy : HasGaussianLaw (fun ω i => Y i ω) P :=
    hg.map (ContinuousLinearMap.pi fun i => innerSL ℝ (e i))
  have hmy (i) : Measurable (Y i) := (innerSL ℝ (e i)).continuous.measurable.comp hm
  have hiy : iIndepFun Y P := by
    apply hy.iIndepFun_of_covariance_eq_zero
    intro i j hij
    have hc := covarianceOperator_inner hμ (e i) (e j)
    rw [show μ = P.map X from rfl, integral_map hm.aemeasurable (by fun_prop)] at hc
    have he : covarianceOperator (P.map X) (e i) = hs.eigenvalues (n := n) rfl i • e i :=
      hs.apply_eigenvectorBasis rfl i
    rw [he, real_inner_smul_left, e.inner_eq_zero hij, mul_zero] at hc
    rw [covariance_eq_sub (hy.eval i).memLp_two (hy.eval j).memLp_two,
      show (∫ ω, Y i ω ∂P) = 0 from hz _,zero_mul,sub_zero]
    exact hc.symm
  have hvar (i) : Var[Y i;P] = ∫ ω, (Y i ω)^2 ∂P := by
    rw [variance_eq_integral (hmy i).aemeasurable,show (∫ ω, Y i ω ∂P) = 0 from hz _]
    simp
  have hnorm (ω : Ω) : ‖X ω‖^2 = ∑ i, Y i ω ^ 2 := by
    simpa only [Y,Real.norm_eq_abs,sq_abs] using (e.sum_sq_norm_inner_right (X ω)).symm
  have htrace : (∫ ω, ‖X ω‖^2 ∂P) = ∑ i, Var[Y i;P] := by
    simp_rw [hnorm,hvar]
    exact integral_finsetSum _ fun i _ => (hy.eval i).memLp_two.integrable_sq
  let f := fun t : ℝ => ENNReal.ofReal (Real.exp (a*t^2))
  have hf : Measurable f := by unfold f; fun_prop
  have hp (ω) : ENNReal.ofReal (Real.exp (a * ‖X ω‖^2)) = ∏ i, f (Y i ω) := by
    rw [hnorm,mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  simp_rw [hp]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ (fun i ω => f (Y i ω))
      (hiy.comp (fun _ => f) fun _ => hf) (fun i => hf.comp (hmy i)),
    htrace,mul_sum,mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine prod_le_prod' fun i _ => scalar (hmy i) (hy.eval i) (hz _) ha ?_
  rw [hvar]
  exact hb _ (e.orthonormal.norm_eq_one i)

end
end ConformalPhi4.BMS.GaussianSquare
