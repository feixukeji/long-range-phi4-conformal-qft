import ConformalQFT.KernelRP
import ConformalQFT.Schur
import ConformalQFT.PointRPApprox

/-! Reflection positivity at separated positive-time point lists. -/

open MeasureTheory Matrix ConformalPhi4 Filter Topology
open scoped ComplexOrder ComplexConjugate

namespace ConformalQFT
namespace PointRP
open KernelRP

variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} {S : Moments} {k : ℕ}

private lemma hermitian (hi : IsScaleInvariantField Δ ν) (F : Fin k → Config → ℂ) :
    (gram ν timePlane.reflect F).IsHermitian := by
  have h := timePlane.preserves hi
  have he : MeasurableEmbedding timePlane.reflect :=
    (MeasurableEquiv.ofInvolutive timePlane.reflect timePlane.involutive_field
      h.measurable).measurableEmbedding
  refine IsHermitian.ext fun i j => ?_
  change conj (∫ φ, conj (F j (timePlane.reflect φ)) * F i φ ∂ν) =
    ∫ φ, conj (F i (timePlane.reflect φ)) * F j φ ∂ν
  rw [← integral_conj, ← h.integral_comp he (fun φ => conj (F i (timePlane.reflect φ)) * F j φ)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  beta_reduce
  rw [map_mul, starRingEnd_self_apply, timePlane.involutive_field φ, mul_comm]

private lemma local_nonneg (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hp : ReflectionPositive ν) (n : Fin k → ℕ) (f : ∀ i, Fin (n i) → SideTest)
    (a : Fin k → ℂ) :
    0 ≤ quadratic (gram ν timePlane.reflect (fun i => monomial (f i))) a := by
  let F := fun i => monomial (f i)
  have hl (i) : MemLp (F i) 2 ν := monomial_memLp hs (f i)
  have hint (i j) : Integrable (fun φ => conj (F i (timePlane.reflect φ)) * F j φ) ν :=
    ((hl i).comp_measurePreserving (timePlane.preserves hi)).star.integrable_mul (hl j)
  have hm : Measurable[localSigma timePlane.side] (fun φ => ∑ i, a i * F i φ) := by
    let : MeasurableSpace Config := localSigma timePlane.side
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (monomial_local (f i))
  have h := hp timePlane (fun φ => ∑ i, a i * F i φ)
    (memLp_finsetSum _ fun i _ => (hl i).const_mul _) ⟨_, hm, EventuallyEq.rfl⟩
  rw [← gram_eval hint]
  exact Complex.nonneg_iff.mpr ⟨h.2, h.1.symm⟩

end PointRP

/-- Reflection matrices for positive-time configurations of arbitrary lengths
are positive semidefinite. Only points within a single list must be distinct. -/
theorem points_positive {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S) (hp : ReflectionPositive ν)
    (k : ℕ) (n : Fin k → ℕ) (x : ∀ i, Fin (n i) → R3)
    (hx : ∀ i, x i ∈ Conf (Fin (n i)) R3) (ht : ∀ i, positiveTimes (x i)) :
    (Matrix.of fun i j => (S (n i + n j) (Fin.append (timePlane.θ ∘ x i) (x j)) : ℂ)).PosSemidef := by
  let M := Matrix.of fun i j => (S (n i + n j) (Fin.append (timePlane.θ ∘ x i) (x j)) : ℂ)
  let f := fun r i => PointRP.tests (x i) (ht i) r
  let F := fun r i => KernelRP.monomial (f r i)
  let A := fun r => gram ν timePlane.reflect (F r)
  have htend (i j : Fin k) : Tendsto (fun r => A r i j) atTop (𝓝 (M i j)) :=
    PointRP.pair_limit hs (hx i) (hx j) (ht i) (ht j)
  change M.PosSemidef
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j => ?_, fun a => ?_⟩
  · exact tendsto_nhds_unique (htend j i).star ((htend i j).congr fun r =>
      ((PointRP.hermitian hi (F r)).apply i j).symm)
  · rw [← quadratic_dot]
    exact quadratic_limit a htend
      (Eventually.of_forall fun r => PointRP.local_nonneg hi hs hp n (f r) a)

end ConformalQFT
