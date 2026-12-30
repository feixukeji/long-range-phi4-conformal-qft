import ConformalQFT.MeshGaussian
import ConformalPhi4.Volume.TiltScalar

/-! Translation of a finite Gaussian by a linear source. We test the
tilted measure against each one-dimensional projection, so the covariance
matrix need only be positive semidefinite. -/
namespace ConformalQFT.Lattice.Mesh.Prefix
open MeasureTheory ProbabilityTheory Matrix ConformalPhi4
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

private lemma projected (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    HasGaussianLaw (fun x => ⟪w,x⟫) (multivariateGaussian 0 A) :=
  IsGaussian.hasGaussianLaw_id.map_fun (innerSL ℝ w)

private lemma centered (A : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    (∫ x, ⟪w,x⟫ ∂multivariateGaussian 0 A) = 0 := by
  change (∫ x, (innerSL ℝ w) x ∂multivariateGaussian 0 A) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian,map_zero]

lemma tilt (hA : A.PosSemidef) (w : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 A).tilted (fun x => ⟪w,x⟫) =
      (multivariateGaussian 0 A).map (fun x => x + toEuclideanCLM (𝕜 := ℝ) A w) := by
  let μ := multivariateGaussian 0 A
  let d := toEuclideanCLM (𝕜 := ℝ) A w
  have hm : Measurable (fun x => x + d) := measurable_id.add_const _
  have := isProbabilityMeasure_tilted (Volume.exp_one (projected A w) (centered A w)).1
  have := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  apply Measure.ext_of_charFun
  funext v
  have hj (t : ℝ) : HasGaussianLaw ((fun x => ⟪w,x⟫) + fun x => t * ⟪v,x⟫) μ := by
    have he : ((fun x => ⟪w,x⟫) + fun x => t * ⟪v,x⟫) = fun x => ⟪w + t • v,x⟫ := by
      ext x
      rw [Pi.add_apply,inner_add_left,real_inner_smul_left]
    rw [he]
    exact projected A _
  have hc : (∫ x, ⟪v,x⟫ * ⟪w,x⟫ ∂μ) = ⟪v,d⟫ := by
    have h := covarianceBilin_apply (μ := μ) IsGaussian.memLp_two_id v w
    simp only [μ,integral_id_multivariateGaussian',sub_zero] at h
    rw [← h,covarianceBilin_multivariateGaussian hA,inner_toEuclideanCLM]
  have ht := Volume.tilt_scalar (projected A w) (centered A w)
    (projected A v) (innerSL ℝ v).continuous.measurable (centered A v) hj hc
  rw [charFun_eq_charFunDual_toDualMap,charFun_eq_charFunDual_toDualMap,
    charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map (InnerProductSpace.toDualMap ℝ _ v).continuous.measurable hm]
  refine congrArg (fun ν => charFun ν 1) (ht.symm.trans ?_)
  exact congrArg (fun f => μ.map f) (funext fun x => (inner_add_right v x d).symm)

lemma translate (hA : A.PosSemidef) (w b : EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ) (hG : Measurable G) :
    let μ := multivariateGaussian 0 A
    let d := toEuclideanCLM (𝕜 := ℝ) A w
    (∫ x, Real.exp ⟪w,x⟫ * G x ∂μ ∗ Measure.dirac b) =
      Real.exp (⟪w,d⟫ / 2 + ⟪w,b⟫) * ∫ x, G x ∂μ ∗ Measure.dirac (b+d) := by
  intro μ d
  let X (x : EuclideanSpace ℝ ι) := ⟪w,x⟫
  have hX : Measurable X := (innerSL ℝ w).continuous.measurable
  have hv : Var[X;μ] = ⟪w,d⟫ := by
    rw [← covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id w,
      covarianceBilin_multivariateGaussian hA,inner_toEuclideanCLM]
  have he : (∫ x, Real.exp (X x) ∂μ) = Real.exp (⟪w,d⟫/2) := by
    rw [← hv]
    exact (Volume.exp_one (projected A w) (centered A w)).2
  have hm (c : EuclideanSpace ℝ ι) : Measurable (fun x => x + c) :=
    measurable_id.add_const _
  have ht : (∫ x, G x ∂μ ∗ Measure.dirac (b+d)) = ∫ x, G (x+b) ∂μ.tilted X := by
    have hGb : Measurable (fun x => G (x+b)) := hG.comp (hm b)
    rw [Measure.conv_dirac, integral_map (hm _).aemeasurable hG.aestronglyMeasurable,
      show μ.tilted X = μ.map (fun x => x+d) from tilt hA w,
      integral_map (hm d).aemeasurable hGb.aestronglyMeasurable]
    simp only [add_assoc,add_comm d b]
  have hXG : Measurable (fun x => Real.exp ⟪w,x⟫ * G x) := hX.exp.mul hG
  rw [ht,integral_tilted,he,← integral_const_mul,Measure.conv_dirac,
    integral_map (hm b).aemeasurable hXG.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [X,inner_add_right,Real.exp_add,smul_eq_mul]
  field_simp

end
end ConformalQFT.Lattice.Mesh.Prefix
