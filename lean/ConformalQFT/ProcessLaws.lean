import ConformalQFT.ProcessExtension
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Finite-dimensional normal laws of a stationary real field. The covariance
matrix may be singular and the evaluation lists may contain repetitions. -/

open ConformalPhi4 MeasureTheory Matrix ProbabilityTheory WithLp
open scoped ComplexOrder NNReal

namespace ConformalQFT.Process
noncomputable section

variable {K : R3 → ℝ}

private def covMat (K : R3 → ℝ) (s : Finset R3) : Matrix s s ℝ :=
  .of fun i j => K (i.val - j.val)

private lemma covMat_psd
    (hp : ∀ (n : ℕ) (x : Fin n → R3), (Matrix.of fun i j => (K (x i - x j) : ℂ)).PosSemidef)
    (s : Finset R3) : (covMat K s).PosSemidef := by
  have h : (Matrix.of fun i j : s => (K (i.val - j.val) : ℂ)).PosSemidef :=
    (posSemidef_submatrix_equiv s.equivFin.symm).mp
      (hp s.card fun i => (s.equivFin.symm i).val)
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · simpa [covMat] using h.isHermitian.apply i j
  · have h' := (posSemidef_iff_dotProduct_mulVec.mp h).2 (fun i => (x i : ℂ))
    rw [← Complex.zero_le_real]
    simpa [covMat, dotProduct, mulVec] using h'

private def marginal (K : R3 → ℝ) (s : Finset R3) : Measure (s → ℝ) :=
  (multivariateGaussian 0 (covMat K s)).map (MeasurableEquiv.toLp 2 (s → ℝ)).symm

private instance (s : Finset R3) : IsGaussian (marginal K s) := by
  rw [marginal, show ⇑(MeasurableEquiv.toLp 2 (s → ℝ)).symm =
    ⇑(EuclideanSpace.equiv s ℝ) from rfl]
  infer_instance

private lemma projective (h : ∀ s, (covMat K s).PosSemidef) :
    IsProjectiveMeasureFamily (α := fun _ => ℝ) (marginal K) := by
  intro I J hJI
  nth_rw 2 [marginal]
  rw [Measure.map_map]
  case hg => exact Finset.measurable_restrict₂ _
  case hf => fun_prop
  have e : (Finset.restrict₂ (π := fun _ => ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
      ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by ext; simp
  have hm : MeasurePreserving ofLp (multivariateGaussian 0 (covMat K J)) (marginal K J) :=
    ⟨by fun_prop, rfl⟩
  rw [e]
  exact (hm.comp (measurePreserving_restrict₂_multivariateGaussian (μ := 0) (h I) hJI)).map_eq.symm

variable {s : Finset R3}

private lemma marginal_mean (K : R3 → ℝ) (s : Finset R3) : ∫ x, x ∂marginal K s = 0 := by
  rw [marginal, integral_map_equiv]
  change ∫ x, (EuclideanSpace.equiv s ℝ) x ∂multivariateGaussian 0 (covMat K s) = 0
  rw [ContinuousLinearEquiv.integral_comp_id_comm, integral_id_multivariateGaussian, map_zero]

private lemma marginal_eval (K : R3 → ℝ) (i : s) : ∫ x, x i ∂marginal K s = 0 := by
  change ∫ x, ContinuousLinearMap.proj (R := ℝ) i x ∂marginal K s = 0
  rw [ContinuousLinearMap.integral_comp_id_comm, marginal_mean, map_zero]
  exact IsGaussian.integrable_id

private lemma marginal_cov (hs : (covMat K s).PosSemidef) (i j : s) :
    cov[fun x => x i, fun x => x j; marginal K s] = K (i.val - j.val) := by
  rw [marginal, covariance_map_equiv]
  exact covariance_eval_multivariateGaussian hs i j

private lemma marginal_increment (hs : (covMat K s).PosSemidef) (i j : s) :
    (marginal K s).map (fun x => x i - x j) =
      gaussianReal 0 (2 * (K 0 - K (i.val - j.val))).toNNReal := by
  have hg (l : s) : HasGaussianLaw (fun x => x l) (marginal K s) :=
    IsGaussian.hasGaussianLaw_id.eval l
  have hv (l : s) : Var[fun x => x l; marginal K s] = K 0 := by
    rw [← covariance_self (hg l).aemeasurable, marginal_cov hs, sub_self]
  rw [HasGaussianLaw.map_eq_gaussianReal, variance_fun_sub (hg i).memLp_two (hg j).memLp_two,
    hv, hv, marginal_cov hs, integral_sub (hg i).integrable (hg j).integrable,
    marginal_eval, marginal_eval, sub_zero]
  · congr 2
    ring
  · exact (IsGaussian.hasGaussianLaw_id.prodMk i j).sub

private lemma marginal_char (hs : (covMat K s).PosSemidef) {n : ℕ}
    (b : Fin n → s) (a : Fin n → ℝ) :
    (∫ φ, Complex.exp (((∑ i, a i * φ (b i) : ℝ) : ℂ) * Complex.I) ∂marginal K s) =
      Complex.exp (-((∑ i, ∑ j, a i * a j * K ((b i).val - (b j).val) : ℝ) : ℂ) / 2) := by
  let L : (s → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj (b i)
  have e : ⇑L = fun φ => ∑ i, a i * φ (b i) := by
    funext φ
    simp [L]
  have h (i : Fin n) : MemLp (fun φ => a i * φ (b i)) 2 (marginal K s) :=
    (IsGaussian.hasGaussianLaw_id.eval (b i)).memLp_two.const_mul _
  have hv : Var[L; marginal K s] =
      ∑ i, ∑ j, a i * a j * K ((b i).val - (b j).val) := by
    rw [e, variance_fun_sum h]
    simp only [covariance_const_mul_left, covariance_const_mul_right, marginal_cov hs, mul_assoc,
      mul_left_comm]
  have he := IsGaussian.charFunDual_eq (μ := marginal K s) L
  rw [charFunDual_apply, integral_complex_ofReal, L.integral_comp_id_comm,
    marginal_mean, map_zero, hv, e] at he
  · simpa [neg_div] using he
  · exact IsGaussian.integrable_id

/-- The product-space process, before passing to a continuous version. -/
lemma exists_gaussian_process
    (hp : ∀ (n : ℕ) (x : Fin n → R3), (Matrix.of fun i j => (K (x i - x j) : ℂ)).PosSemidef) :
    ∃ μ : Measure (R3 → ℝ), IsProbabilityMeasure μ ∧
      (∀ x y, μ.map (fun φ => φ x - φ y) = gaussianReal 0 (2 * (K 0 - K (x - y))).toNNReal) ∧
      ∀ (n : ℕ) (x : Fin n → R3) (a : Fin n → ℝ),
        (∫ φ, Complex.exp (((∑ i, a i * φ (x i) : ℝ) : ℂ) * Complex.I) ∂μ) =
          Complex.exp (-((∑ i, ∑ j, a i * a j * K (x i - x j) : ℝ) : ℂ) / 2) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_projective_limit (projective (covMat_psd hp))
  refine ⟨μ, hμ.isProbabilityMeasure, ?_, ?_⟩
  · intro x y
    let s : Finset R3 := {x, y}
    have h := marginal_increment (covMat_psd hp s) ⟨x, by simp [s]⟩ ⟨y, by simp [s]⟩
    rw [← hμ s, Measure.map_map] at h
    · exact h
    · fun_prop
    · exact Finset.measurable_restrict s
  · intro n x a
    let s := Finset.univ.image x
    let b : Fin n → s := fun i => ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have h := marginal_char (covMat_psd hp s) b a
    rw [← hμ s, integral_map (Finset.measurable_restrict s).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))] at h
    exact h

end
end ConformalQFT.Process
