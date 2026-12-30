import ConformalPhi4.Volume.Moment

/-! Scalar Gaussian change of law for a jointly Gaussian pair.
The proof also covers singular covariance matrices. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma exp_center (hx : HasGaussianLaw X μ) (hz : ∫ x, X x ∂μ = 0) (t : ℝ) :
    Integrable (fun x => Real.exp (t*X x)) μ ∧
    (∫ x, Real.exp (t*X x) ∂μ) = Real.exp (t^2*Var[X;μ]/2) := by
  obtain ⟨hi,he⟩ := Source.factor_mean hx hz t
  have hu (x) : Real.exp (t*X x) = Real.exp (t^2*Var[X;μ]/2) * Source.factor μ X t x := by
    rw [Source.factor,← Real.exp_add]; congr 1; ring
  simp_rw [hu]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,he,mul_one]⟩

omit [IsProbabilityMeasure μ] in
lemma exp_one (hx : HasGaussianLaw X μ) (hz : ∫ x, X x ∂μ = 0) :
    Integrable (fun x => Real.exp (X x)) μ ∧
    (∫ x, Real.exp (X x) ∂μ) = Real.exp (Var[X;μ]/2) := by
  simpa using exp_center hx hz 1

theorem tilt_scalar (hx : HasGaussianLaw X μ) (hz : ∫ x, X x ∂μ = 0)
    (hy : HasGaussianLaw Y μ) (hm : Measurable Y) (hw : ∫ x, Y x ∂μ = 0)
    (hg : ∀ t : ℝ, HasGaussianLaw (X + fun x => t * Y x) μ)
    {c : ℝ} (hc : (∫ x, Y x * X x ∂μ) = c) :
    μ.map (fun x => Y x + c) = (μ.tilted X).map Y := by
  have := isProbabilityMeasure_tilted (exp_one hx hz).1
  have hcov : cov[X,Y;μ] = c := by
    unfold ProbabilityTheory.covariance
    simp only [hz,hw,sub_zero,mul_comm (X _)]
    exact hc
  have he (t : ℝ) : (fun x => Real.exp (t*(Y x+c))) =
      fun x => Real.exp (t*Y x) * Real.exp (t*c) :=
    funext fun _ => by rw [mul_add,Real.exp_add]
  have hm' : mgf (fun x => Y x+c) μ = mgf Y (μ.tilted X) := by
    funext t
    have ht : ∫ x, (X + fun x => t * Y x) x ∂μ = 0 := by
      simp only [Pi.add_apply,integral_add hx.integrable (hy.integrable.const_mul t),
        integral_const_mul,hz,hw,mul_zero,add_zero]
    rw [mgf,mgf,he,integral_mul_const,(exp_center hy hw t).2,
      integral_exp_tilted,(exp_one (hg t) ht).2,(exp_one hx hz).2,variance_add hx.memLp_two
      (hy.memLp_two.const_mul t),variance_const_mul,covariance_const_mul_right,hcov,
      ← Real.exp_add,← Real.exp_sub]
    congr 1
    ring
  have hu : integrableExpSet (fun x => Y x+c) μ = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    change Integrable (fun x => Real.exp (t*(Y x+c))) μ
    rw [he]; exact (exp_center hy hw t).1.mul_const _
  refine Measure.ext_of_complexMGF_eq (hm.add_const c).aemeasurable hm.aemeasurable
    (funext fun z => eqOn_complexMGF_of_mgf hm' ?_)
  simp only [Set.mem_ofPred_eq,hu,interior_univ,Set.mem_univ]

end
end ConformalPhi4.Volume
