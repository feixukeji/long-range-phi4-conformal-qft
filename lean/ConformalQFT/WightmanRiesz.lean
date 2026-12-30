import ConformalQFT.WightmanMotion
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! Scalar spectral measures of a commuting family. We use Riesz
representation on the compact character space of the operator algebra.
The construction also works for the zero vector. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1100000

section Riesz
open CompactlySupported CompactlySupportedContinuousMap
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X]

private def embed (f : C_c(X,ℝ)) : C(X,ℂ) :=
  ⟨fun x => (f x : ℂ),by fun_prop⟩

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma factor {f : C_c(X,ℝ)} (h : 0 ≤ f) :
    ∃ g : C(X,ℂ), embed f = star g * g := by
  refine ⟨⟨fun x => (Real.sqrt (f x) : ℂ),by fun_prop⟩,?_⟩
  ext x
  simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,ContinuousMap.coe_mk,embed,
    Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (h x)]

private def positive (φ : C(X,ℂ) →ₗ[ℂ] ℂ) (hφ : ∀ f, 0 ≤ (φ (star f * f)).re) :
    C_c(X,ℝ) →ₚ[ℝ] ℝ := by
  let L : C_c(X,ℝ) →ₗ[ℝ] ℝ := {
    toFun f := (φ (embed f)).re
    map_add' f g := by
      rw [show embed (f+g) = embed f + embed g by ext; simp [embed],map_add,Complex.add_re]
    map_smul' c f := by
      rw [show embed (c • f) = (c:ℂ) • embed f by ext; simp [embed],map_smul]
      simp }
  refine PositiveLinearMap.mk₀ L fun f hf => ?_
  change 0 ≤ (φ (embed f)).re
  obtain ⟨g,hg⟩ := factor hf
  rw [hg]
  exact hφ g

lemma riesz (φ : C(X,ℂ) →ₗ[ℂ] ℂ) (hφ : ∀ f, 0 ≤ (φ (star f * f)).re)
    (hs : ∀ f, φ (star f) = conj (φ f)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X,ℂ), (∫ x, f x ∂μ) = φ f := by
  let μ := RealRMK.rieszMeasure (positive φ hφ)
  have hi (f : C(X,ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre (f : C(X,ℂ)) : (∫ x, f x ∂μ).re = (φ f).re := by
    let g : C_c(X,ℝ) := {
      toFun x := (f x).re
      continuous_toFun := by fun_prop
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    have he : embed g + embed g = f + star f := by
      ext x
      simp [embed,g,Complex.ext_iff]
    have he' := congrArg (fun a => (φ a).re) he
    simp only [map_add,Complex.add_re,hs,Complex.conj_re] at he'
    refine (integral_re (hi f)).symm.trans ?_
    exact (RealRMK.integral_rieszMeasure (positive φ hφ) g).trans
      (show (φ (embed g)).re = (φ f).re by linarith)
  refine ⟨μ,inferInstance,fun f => Complex.ext (hre f) ?_⟩
  have he := hre (Complex.I • f)
  simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,map_smul,
    Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_inj] at he
  exact he
end Riesz

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

section State
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Type} [CommCStarAlgebra A]
open WeakDual

def vectorState (π : A →⋆ₐ[ℂ] Op H) (v : H) : A →ₗ[ℂ] ℂ where
  toFun a := ⟪v,π a v⟫_ℂ
  map_add' a b := by simp [inner_add_right]
  map_smul' c a := by simp [inner_smul_right]

lemma vectorState_star (π : A →⋆ₐ[ℂ] Op H) (v : H) (a : A) :
    vectorState π v (star a) = conj (vectorState π v a) := by
  change ⟪v,π (star a) v⟫_ℂ = conj ⟪v,π a v⟫_ℂ
  rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

lemma vectorState_pos (π : A →⋆ₐ[ℂ] Op H) (v : H) (a : A) :
    0 ≤ (vectorState π v (star a * a)).re := by
  change 0 ≤ (⟪v,π (star a * a) v⟫_ℂ).re
  rw [map_mul,map_star,ContinuousLinearMap.star_eq_adjoint]
  change 0 ≤ (⟪v,(π a).adjoint (π a v)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := π a v)

lemma integral_state (π : A →⋆ₐ[ℂ] Op H) (v : H)
    [MeasurableSpace (characterSpace ℂ A)] [BorelSpace (characterSpace ℂ A)] :
    ∃ μ : Measure (characterSpace ℂ A), IsFiniteMeasure μ ∧
      ∀ a : A, (∫ χ, χ a ∂μ) = ⟪v,π a v⟫_ℂ := by
  let e := gelfandStarTransform A
  let φ := (vectorState π v).comp e.symm.toAlgEquiv.toLinearMap
  have hs (f) : φ (star f) = conj (φ f) := by
    change vectorState π v (e.symm (star f)) = _
    rw [map_star]
    exact vectorState_star π v _
  have hp (f) : 0 ≤ (φ (star f * f)).re := by
    change 0 ≤ (vectorState π v (e.symm (star f * f))).re
    rw [map_mul,map_star]
    exact vectorState_pos π v _
  obtain ⟨μ,hμ,he⟩ := riesz φ hp hs
  refine ⟨μ,hμ,fun a => (he (e a)).trans ?_⟩
  change vectorState π v (e.symm (e a)) = _
  rw [e.symm_apply_apply]
  rfl

end State
end
end ConformalQFT.Spacetime.Spectral
