import ConformalQFT.LatticeDefinitions
import ConformalQFT.ProcessLaws
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! A centered Gaussian field on the full lattice. The finite covariance
matrices need only be positive semidefinite, including for singular kernels. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory ProbabilityTheory ConformalPhi4 Filter Topology Set

noncomputable section

private def latticeCov (c : Site → ℝ) (I : Finset Site) : Matrix I I ℝ :=
  Matrix.of fun i j => c (i.val-j.val)

private lemma latticeCov_psd {c : Site → ℝ} (he : ∀ z, c (-z) = c z)
    (hp : ∀ (n : ℕ) (z : Fin n → Site) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * c (z i-z j)) (I : Finset Site) :
    (latticeCov c I).PosSemidef := by
  let z (i : Fin I.card) := (I.equivFin.symm i).val
  apply (Matrix.posSemidef_submatrix_equiv I.equivFin.symm).mp
  change (Matrix.of fun i j => c (z i-z j)).PosSemidef
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j => ?_, fun a => ?_⟩
  · rw [Matrix.of_apply, Matrix.of_apply, star_trivial, ← neg_sub (z i) (z j), he]
  · refine (hp _ z a).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def latticeMarginal (c : Site → ℝ) (I : Finset Site) : Measure (I → ℝ) :=
  (multivariateGaussian 0 (latticeCov c I)).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

private instance (c : Site → ℝ) (I : Finset Site) : IsGaussian (latticeMarginal c I) := by
  rw [latticeMarginal, show ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm =
    ⇑(EuclideanSpace.equiv I ℝ) from rfl]
  infer_instance

private lemma lattice_projective {c : Site → ℝ} (hc : ∀ I, (latticeCov c I).PosSemidef) :
    IsProjectiveMeasureFamily (α := fun _ => ℝ) (latticeMarginal c) := by
  intro I J hJI
  have hm : MeasurePreserving WithLp.ofLp (multivariateGaussian 0 (latticeCov c J))
      (latticeMarginal c J) := ⟨by fun_prop, rfl⟩
  have hr := measurePreserving_restrict₂_multivariateGaussian (μ := 0) (hc I) hJI
  nth_rw 2 [latticeMarginal]
  rw [Measure.map_map]
  case hg => exact Finset.measurable_restrict₂ hJI
  case hf => fun_prop
  have he : Finset.restrict₂ (π := fun _ => ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm =
      WithLp.ofLp ∘ EuclideanSpace.restrict₂ hJI := by ext; simp
  rw [he]
  exact (hm.comp hr).map_eq.symm

private lemma lattice_mean (c : Site → ℝ) {I : Finset Site} (i : I) :
    (∫ x, x i ∂latticeMarginal c I) = 0 := by
  rw [latticeMarginal, integral_map_equiv]
  change (∫ x, EuclideanSpace.proj (𝕜 := ℝ) i x ∂multivariateGaussian 0 (latticeCov c I)) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm, integral_id_multivariateGaussian, map_zero]
  exact IsGaussian.integrable_id

private lemma lattice_second {c : Site → ℝ} {I : Finset Site}
    (hc : (latticeCov c I).PosSemidef) (i j : I) :
    (∫ x, x i * x j ∂latticeMarginal c I) = c (i.val-j.val) := by
  have h : cov[fun x => x i, fun x => x j; latticeMarginal c I] = c (i.val-j.val) := by
    rw [latticeMarginal, covariance_map_equiv]
    exact covariance_eval_multivariateGaussian hc i j
  simpa only [covariance, lattice_mean, sub_zero] using h

theorem lattice_gaussian {c : Site → ℝ} (he : ∀ z, c (-z) = c z)
    (hp : ∀ (n : ℕ) (z : Fin n → Site) (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * c (z i-z j)) :
    ∃ μ : State, IsProbabilityMeasure μ ∧ IsGaussianProcess (fun i (σ : Spin) => σ i) μ ∧
      (∀ z, (∫ σ, σ z ∂μ) = 0) ∧ ∀ z w, (∫ σ, σ z * σ w ∂μ) = c (z-w) := by
  have hc := latticeCov_psd he hp
  obtain ⟨μ, hμ⟩ := Process.exists_projective_limit (lattice_projective hc)
  refine ⟨μ, hμ.isProbabilityMeasure, ⟨fun I => ⟨?_⟩⟩, ?_, ?_⟩
  · change IsGaussian (μ.map (Finset.restrict (π := fun _ => ℝ) I))
    rw [hμ I]
    infer_instance
  · intro z
    let I : Finset Site := {z}
    have h := lattice_mean c (I := I) ⟨z, by simp [I]⟩
    rw [← hμ I, integral_map (Finset.measurable_restrict I).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))] at h
    exact h
  · intro z w
    let I : Finset Site := {z,w}
    have h := lattice_second (hc I) ⟨z, by simp [I]⟩ ⟨w, by simp [I]⟩
    rw [← hμ I, integral_map (Finset.measurable_restrict I).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))] at h
    exact h

end
end ConformalQFT.Lattice.Mesh
