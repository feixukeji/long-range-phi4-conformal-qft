import ConformalQFT.Schur
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-! Hilbert realization of semidefinite forms and extension of maps on generators. -/

namespace ConformalQFT

open Set Matrix
open scoped InnerProductSpace ComplexOrder ComplexConjugate

/-- Enumerate the support without needing an element of the ambient index type. -/
private lemma sum_on_support {ι E : Type} [AddCommMonoid E] (a : ι →₀ ℂ) (g : ι → ℂ → E) :
    a.sum g = ∑ k : Fin a.support.card,
      g (a.support.equivFin.symm k).val (a (a.support.equivFin.symm k).val) := by
  rw [Finsupp.sum, ← a.support.sum_coe_sort, ← a.support.equivFin.symm.sum_comp]

/-- The form on formal finite sums, before identification of null vectors. -/
@[instance_reducible]
private noncomputable def kernelCore {ι : Type} (K : ι → ι → ℂ)
    (hp : ∀ (n : ℕ) (x : Fin n → ι), (Matrix.of fun i j => K (x i) (x j)).PosSemidef) :
    PreInnerProductSpace.Core ℂ (ι →₀ ℂ) where
  inner a b := a.sum fun i z => b.sum fun j w => conj z * w * K i j
  conj_inner_symm a b := by
    have hk (i j : ι) : conj (K j i) = K i j := (hp 2 ![i,j]).isHermitian.apply 0 1
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum, map_mul, starRingEnd_self_apply, hk]
    exact Finsupp.sum_congr fun _ _ => Finsupp.sum_congr fun _ _ => by ring
  re_inner_nonneg a := by
    let x := fun i => (a.support.equivFin.symm i).val
    have h := quadratic_nonneg (hp _ x) (fun i => a (x i))
    simp only [sum_on_support]
    exact (Complex.nonneg_iff.mp h).1
  add_left a b c := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left a b z := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, mul_assoc]

/-- The separated completion of the formal linear combinations realizes `K`.
No strict positivity or linear independence is needed. -/
theorem realize_kernel {ι : Type} (K : ι → ι → ℂ)
    (hp : ∀ (n : ℕ) (x : Fin n → ι), (Matrix.of fun i j => K (x i) (x j)).PosSemidef) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : ι → H),
      Dense (Submodule.span ℂ (range v) : Set H) ∧ ∀ i j, ⟪v i, v j⟫_ℂ = K i j := by
  let core := kernelCore K hp
  let _ : SeminormedAddCommGroup (ι →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ (ι →₀ ℂ) := .ofCore core
  let H := UniformSpace.Completion (ι →₀ ℂ)
  let v : ι → H := fun i => (Finsupp.single i (1 : ℂ) : ι →₀ ℂ)
  refine ⟨H, inferInstance, inferInstance, inferInstance, v, ?_, fun i j => ?_⟩
  · refine Dense.mono ?_ (UniformSpace.Completion.denseRange_coe (α := ι →₀ ℂ))
    rintro _ ⟨a, rfl⟩
    induction a using Finsupp.induction with
    | zero => exact Submodule.zero_mem _
    | single_add i z a _ _ ih =>
      rw [UniformSpace.Completion.coe_add, ← Finsupp.smul_single_one,
        UniformSpace.Completion.coe_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self i))) ih
  · unfold v
    rw [UniformSpace.Completion.inner_coe]
    change (Finsupp.single i (1 : ℂ)).sum (fun k z =>
      (Finsupp.single j (1 : ℂ)).sum fun l w => conj z * w * K k l) = K i j
    simp [Finsupp.sum_single_index]

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma dense_linearCombination {v : ι → H}
    (hd : Dense (Submodule.span ℂ (range v) : Set H)) :
    DenseRange (Finsupp.linearCombination ℂ v) := by
  rw [← Finsupp.range_linearCombination] at hd
  exact hd

/-- The comparison for finite sums forces every linear relation among the
source vectors to hold among the target vectors as well. -/
theorem extend_contraction (v w : ι → H) (hd : Dense (Submodule.span ℂ (range v) : Set H))
    (h : ∀ (n : ℕ) (x : Fin n → ι) (a : Fin n → ℂ), ‖∑ i, a i • w (x i)‖ ≤ ‖∑ i, a i • v (x i)‖) :
    ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧ ∀ i, A (v i) = w i := by
  have hv := dense_linearCombination hd
  have hb (a : ι →₀ ℂ) : ‖Finsupp.linearCombination ℂ w a‖ ≤
      1 * ‖Finsupp.linearCombination ℂ v a‖ := by
    simp only [one_mul, Finsupp.linearCombination_apply, sum_on_support]
    exact h _ (fun i => (a.support.equivFin.symm i).val) (fun i => a (a.support.equivFin.symm i).val)
  refine ⟨_, LinearMap.opNorm_extendOfNorm_le hv zero_le_one hb, fun i => ?_⟩
  simpa using LinearMap.extendOfNorm_eq (f := Finsupp.linearCombination ℂ w)
    hv ⟨1, hb⟩ (Finsupp.single i 1)

/-- Equality of Gram matrices on two total families gives a unitary map. -/
theorem extend_unitary (v w : ι → H) (hd : Dense (Submodule.span ℂ (range v) : Set H))
    (hd' : Dense (Submodule.span ℂ (range w) : Set H))
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ A : H ≃ₗᵢ[ℂ] H, ∀ i, A (v i) = w i := by
  let e := LinearEquiv.refl ℂ (ι →₀ ℂ)
  have hv := dense_linearCombination hd
  have hw := dense_linearCombination hd'
  have hn (a : ι →₀ ℂ) : ‖Finsupp.linearCombination ℂ w (e a)‖ = ‖Finsupp.linearCombination ℂ v a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), e, LinearEquiv.refl_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, h]
  refine ⟨e.extendOfIsometry _ _ hv hw hn, fun i => ?_⟩
  simpa [e] using e.extendOfIsometry_eq _ _ hv hw hn (Finsupp.single i 1)

end ConformalQFT
