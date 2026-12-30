import ConformalQFT.MeshMatrix
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The normalized Gibbs density with positive definite precision `A` is
the centered Gaussian with covariance `A⁻¹`, in product coordinates. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Matrix ProbabilityTheory

variable {ι : Type} [Fintype ι]

noncomputable def quadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) :=
  (∑ i, ∑ j, x i * A i j * x j) / 2

private lemma quadratic_dot (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadratic A x = x ⬝ᵥ (A *ᵥ x) / 2 := by
  rw [quadratic, dot_mulVec_eq_sum_sum, Finset.sum_comm]

private lemma quadratic_smul (A : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    quadratic A (r • x) = r^2 * quadratic A x := by
  rw [quadratic_dot, quadratic_dot, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Compactness gives a common positive lower bound on the unit sphere.
This also applies when the index type, and hence the sphere, is empty. -/
private lemma quadratic_lower {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c > (0:ℝ), ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ quadratic A x := by
  let Q (y : EuclideanSpace ℝ ι) := quadratic A y.ofLp
  have hc : Continuous Q := by
    have hq : Continuous (quadratic A) := by unfold quadratic; fun_prop
    exact hq.comp (PiLp.continuous_ofLp 2 _)
  have hp (y : EuclideanSpace ℝ ι) (hy : y ∈ Metric.sphere (0:EuclideanSpace ℝ ι) 1) :
      0 < Q y := by
    have hne : y.ofLp ≠ 0 := by
      intro he
      have : y = 0 := congrArg (WithLp.toLp 2) he
      simp [this] at hy
    unfold Q
    rw [quadratic_dot]
    exact half_pos (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne)
  obtain ⟨c,hc₀,hmin⟩ := (isCompact_sphere (0:EuclideanSpace ℝ ι) 1).exists_forall_le'
    hc.continuousOn hp
  refine ⟨c,hc₀,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, quadratic]
  let y := WithLp.toLp 2 x
  have hy : y ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
  have h := hmin ((‖y‖⁻¹ : ℝ) • y) (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
  change c ≤ quadratic A ((‖y‖⁻¹ : ℝ) • x) at h
  rw [quadratic_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
    EuclideanSpace.real_norm_sq_eq] at h
  exact h

theorem normal_integrable [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Integrable (fun x => Real.exp (-quadratic A x)) := by
  obtain ⟨c,hc,hbound⟩ := quadratic_lower hA
  have hi : Integrable (fun x : ι → ℝ => ∏ i, Real.exp (-c * x i ^ 2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-c * t^2))
      fun _ => integrable_exp_neg_mul_sq hc
  refine hi.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (show Continuous (fun x => Real.exp (-quadratic A x)) by
      unfold quadratic; fun_prop).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Finset.mul_sum, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (hbound x))

variable [DecidableEq ι]

private lemma complete_square {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x : ι → ℝ) (t : ℝ) :
    -quadratic A x + t * (b ⬝ᵥ x) =
      (b ⬝ᵥ (A⁻¹ *ᵥ b)) * t^2 / 2 + -quadratic A (x - t • (A⁻¹ *ᵥ b)) := by
  let y := A⁻¹ *ᵥ b
  have hy : A *ᵥ y = b := by
    rw [show y = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), one_mulVec]
  have ht : Aᵀ = A := isHermitian_iff_isSymm.mp hA.isHermitian
  have he : y ⬝ᵥ (A *ᵥ x) = b ⬝ᵥ x := by
    have h := dotProduct_transpose_mulVec A y x
    rw [ht, hy, dotProduct_comm x b] at h
    exact h
  change _ = (b ⬝ᵥ y) * t^2 / 2 + -quadratic A (x - t • y)
  simp only [quadratic_dot, mulVec_sub, mulVec_smul, hy, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he, dotProduct_comm x b, dotProduct_comm y b]
  ring

/-- Translation by `t A⁻¹ b` removes the linear term without changing the
normalizing integral. -/
private lemma normal_mgf {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) (t : ℝ) :
    mgf (fun x => b ⬝ᵥ x) (MeasureTheory.volume.tilted (fun x => -quadratic A x)) t =
      Real.exp ((b ⬝ᵥ (A⁻¹ *ᵥ b)) * t^2 / 2) := by
  have hp := integral_exp_pos (f := fun x => -quadratic A x) (normal_integrable hA)
  rw [mgf, integral_exp_tilted _ (fun x => t * (b ⬝ᵥ x))]
  simp only [Pi.add_apply, complete_square hA, Real.exp_add]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (-quadratic A x)),
    mul_div_cancel_right₀ _ hp.ne']

private lemma normal_characteristic {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) :
    complexMGF (fun x => b ⬝ᵥ x) (MeasureTheory.volume.tilted (fun x => -quadratic A x))
      Complex.I = Complex.exp (-(↑(b ⬝ᵥ (A⁻¹ *ᵥ b)) : ℂ) / 2) := by
  have hv : 0 ≤ b ⬝ᵥ (A⁻¹ *ᵥ b) := by
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg b
  let v : NNReal := ⟨_,hv⟩
  have hm : mgf id (gaussianReal 0 v) =
      mgf (fun x => b ⬝ᵥ x) (MeasureTheory.volume.tilted (fun x => -quadratic A x)) := by
    funext t
    rw [mgf_id_gaussianReal, normal_mgf hA]
    simp only [zero_mul, zero_add]
    rfl
  have he := eqOn_complexMGF_of_mgf hm
    (show Complex.I.re ∈ interior (integrableExpSet id (gaussianReal 0 v)) by simp)
  rw [← he, complexMGF_id_gaussianReal, Complex.I_sq]
  simp [v]
  rfl

theorem normal_density {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (MeasureTheory.volume : Measure (ι → ℝ)).tilted (fun x => -quadratic A x) =
      (multivariateGaussian 0 A⁻¹).map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm := by
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.map_map_symm]
  apply Measure.ext_of_charFun
  funext b
  rw [charFun_multivariateGaussian hA.inv.posSemidef, charFun_apply,
    integral_map (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable (by fun_prop)]
  simpa only [complexMGF, EuclideanSpace.inner_eq_star_dotProduct, MeasurableEquiv.coe_toLp,
    WithLp.ofLp_toLp, star_trivial, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub, neg_div, mul_comm Complex.I] using normal_characteristic hA b.ofLp

end ConformalQFT.Lattice.Mesh
