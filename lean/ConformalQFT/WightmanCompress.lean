import ConformalQFT.WightmanVitali
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Finite compressions of a symmetric local orbit. Compressing the
shift to the span of a grid makes it a finite self-adjoint operator;
all shifts except the final one are still exact. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma symmetric_extension {ι : Type} (u v : ι → H) (ht : Submodule.span ℂ (range u) = ⊤)
    (hs : ∀ i j, ⟪v i,u j⟫_ℂ = ⟪u i,v j⟫_ℂ) :
    ∃ T : H →ₗ[ℂ] H, T.IsSymmetric ∧ ∀ i, T (u i) = v i := by
  let U := Finsupp.linearCombination ℂ u
  let V := Finsupp.linearCombination ℂ v
  have he : LinearMap.range U = ⊤ := (Finsupp.range_linearCombination ..).trans ht
  obtain ⟨R,hR⟩ := U.exists_rightInverse_of_surjective he
  have hr (x : H) : U (R x) = x := DFunLike.congr_fun hR x
  have h (a b) : ⟪V a,U b⟫_ℂ = ⟪U a,V b⟫_ℂ := by
    simp only [U,V,Finsupp.linearCombination_apply,Finsupp.sum_inner,Finsupp.inner_sum,
      inner_smul_left,inner_smul_right,hs]
  refine ⟨V.comp R,fun x y => ?_,fun i => ext_inner_right ℂ fun y => ?_⟩
  · simpa only [hr,LinearMap.comp_apply] using h (R x) (R y)
  · have he' := h (R (u i)) (R y)
    rw [hr,hr] at he'
    refine he'.trans ?_
    have h' := h (Finsupp.single i 1) (R y)
    rw [hr] at h'
    simpa [U,V] using h'.symm

lemma compress (u : ℕ → H) (N : ℕ)
    (hs : ∀ i ≤ N, ∀ j ≤ N, ⟪u (i+1),u j⟫_ℂ = ⟪u i,u (j+1)⟫_ℂ) :
    ∃ (K : Submodule ℂ H) (_ : FiniteDimensional ℂ K) (T : K →ₗ[ℂ] K) (v : K),
      T.IsSymmetric ∧ ∀ i ≤ N, ((T^i) v : H) = u i := by
  let w (i : Fin (N+1)) := u i
  let K := Submodule.span ℂ (range w)
  have hK : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_range w)
  have hw (i : Fin (N+1)) : w i ∈ K := Submodule.subset_span (mem_range_self _)
  let V (i : Fin (N+1)) : K := ⟨w i,hw i⟩
  let W (i : Fin (N+1)) : K := K.orthogonalProjectionOnto (u (i+1))
  obtain ⟨T,hT,ht⟩ := symmetric_extension V W ((K.span_range_subtype_eq_top_iff hw).mpr rfl)
    (fun i j => by
      unfold W
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact hs _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt))
  refine ⟨K,hK,T,V 0,hT,fun i hi => ?_⟩
  suffices he : (T^i) (V 0) = V ⟨i,by omega⟩ from congrArg Subtype.val he
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega),ht]
    exact K.orthogonalProjectionOnto_mem_subspace_eq_self (V ⟨i+1,by omega⟩)

lemma diagonalize (u : ℕ → H) (N : ℕ)
    (hs : ∀ i ≤ N, ∀ j ≤ N, ⟪u (i+1),u j⟫_ℂ = ⟪u i,u (j+1)⟫_ℂ) :
    ∃ (d : ℕ) (B : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) (a : Fin d → ℝ) (c : Fin d → ℂ),
      ∀ k ≤ N, B (WithLp.toLp 2 (fun i => (a i : ℂ)^k * c i)) = u k := by
  obtain ⟨K,hK,T,v,hT,ht⟩ := compress u N hs
  let d := Module.finrank ℂ K
  let b := hT.eigenvectorBasis (show Module.finrank ℂ K = d from rfl)
  let a := hT.eigenvalues (show Module.finrank ℂ K = d from rfl)
  have he (k : ℕ) (i : Fin d) : b.repr ((T^k) v) i = (a i : ℂ)^k * b.repr v i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,show b.repr (T ((T^k) v)) i =
        a i * b.repr ((T^k) v) i from hT.eigenvectorBasis_apply_self_apply rfl _ _,ih,pow_succ']
      ring
  refine ⟨d,K.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,a,fun i => b.repr v i,fun k hk => ?_⟩
  rw [show WithLp.toLp 2 (fun i => (a i : ℂ)^k * b.repr v i) = b.repr ((T^k) v)
    from by ext i; exact (he k i).symm]
  change (b.repr.symm (b.repr ((T^k) v)) : H) = _
  rw [b.repr.symm_apply_apply]
  exact ht k hk

end
end ConformalQFT.Spacetime.Wick
