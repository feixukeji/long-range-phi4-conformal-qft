import ConformalPhi4.BMSLayerNorms
import ConformalPhi4.BMSLayerPolymers
import ConformalPhi4.BMSRemainderSpace

/-! Transport of B0 activities and the two weighted polymer norms. -/

namespace ConformalPhi4.BMS

open Tiling
open Filter Topology
open Classical

variable {σ : ℕ} {hσ : 2 ≤ σ} {L i j : ℕ}

/-- An activity on the target level pulled back to a polymer in the source level. -/
noncomputable def relabelRemainder (L i j : ℕ) (R : RemainderData σ hσ) : RemainderData σ hσ :=
  fun X φ => if hX : IsPoly L i X then
    R (X.image (blockAtLayer j)) (layerFieldEquiv hX.2 j φ)
  else 0

theorem relabelRemainder_supported (R : RemainderData σ hσ) :
    SupportedOnPolymers L i (relabelRemainder L i j R) := by
  intro X hX φ
  exact dif_neg hX

theorem relabelRemainder_globalFieldNorm (hL : 0 < L) (p h κ : ℝ)
    {R : RemainderData σ hσ} (hR : ∀ X, IsPoly L j X → ContDiff ℝ 9 (R X)) :
    globalFieldNorm L i p h κ (relabelRemainder L i j R) = globalFieldNorm L j p h κ R := by
  unfold globalFieldNorm
  apply polymerNorm_blockAtLayer hL
  intro X hX
  have he : relabelRemainder L i j R X = R (X.image (blockAtLayer j)) ∘ layerFieldEquiv hX.2 j := by
    funext φ
    exact dif_pos hX
  rw [he]
  exact layerFieldEquiv_fieldNorm hX.2 j h κ (hR _ (isPoly_blockAtLayer hL hX))

theorem relabelRemainder_globalZeroNorm (hL : 0 < L) (p h : ℝ)
    {R : RemainderData σ hσ} (hR : ∀ X, IsPoly L j X → ContDiff ℝ 9 (R X)) :
    globalZeroNorm L i p h (relabelRemainder L i j R) = globalZeroNorm L j p h R := by
  unfold globalZeroNorm
  apply polymerNorm_blockAtLayer hL
  intro X hX
  have he : relabelRemainder L i j R X = R (X.image (blockAtLayer j)) ∘ layerFieldEquiv hX.2 j := by
    funext φ
    exact dif_pos hX
  rw [he]
  exact layerFieldEquiv_zeroFieldNorm hX.2 j h (hR _ (isPoly_blockAtLayer hL hX))

set_option maxHeartbeats 900000 in
/-- The differential and directional continuity conditions of B0 are invariant under relabeling. -/
noncomputable def Activity.pullLayer {X : Finset Blk} (hX : ∀ x ∈ X, x.lev = i)
    (K : Activity σ hσ (X.image (blockAtLayer j))) : Activity σ hσ X := by
  let T := layerFieldEquiv (hσ := hσ) hX j
  let A := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv (n : ℕ) (hn : n ≤ 9) (φ : Field σ hσ X) :
      iteratedFDeriv ℝ n (K.toFun ∘ T) φ =
        (iteratedFDeriv ℝ n K.toFun (T φ)).compContinuousLinearMap (fun _ => A) :=
    A.iteratedFDeriv_comp_right K.smooth φ (by exact_mod_cast hn)
  refine ⟨K.toFun ∘ T, K.smooth.comp A.contDiff, ?_, ?_⟩
  · intro n hn φ
    rw [hderiv n hn φ]
    change sharp (directionNorm σ hσ X) ((iteratedFDeriv ℝ n K.toFun (T φ)).compContinuousLinearMap
      (fun _ => (layerFieldEquiv hX j).toContinuousLinearEquiv.toContinuousLinearMap)) ≠ ⊤
    rw [layerFieldEquiv_sharp]
    exact K.finiteSharp n hn (T φ)
  · intro n hn φ
    have hT : Tendsto T (𝓝 φ) (𝓝 (T φ)) := A.continuous.continuousAt
    refine ((K.continuousSharp n hn (T φ)).comp hT).congr' (Eventually.of_forall fun ψ => ?_)
    change sharp (directionNorm σ hσ (X.image (blockAtLayer j)))
        (iteratedFDeriv ℝ n K.toFun (T ψ) - iteratedFDeriv ℝ n K.toFun (T φ)) =
      sharp (directionNorm σ hσ X)
        (iteratedFDeriv ℝ n (K.toFun ∘ T) ψ - iteratedFDeriv ℝ n (K.toFun ∘ T) φ)
    rw [hderiv n hn ψ, hderiv n hn φ]
    have heq : (iteratedFDeriv ℝ n K.toFun (T ψ)).compContinuousLinearMap (fun _ => A) -
        (iteratedFDeriv ℝ n K.toFun (T φ)).compContinuousLinearMap (fun _ => A) =
      (iteratedFDeriv ℝ n K.toFun (T ψ) - iteratedFDeriv ℝ n K.toFun (T φ)).compContinuousLinearMap
        (fun _ => A) := by
      exact ContinuousMultilinearMap.ext fun _ => rfl
    rw [heq]
    exact (layerFieldEquiv_sharp hX j _).symm

theorem relabelRemainder_regular (hL : 0 < L) {R : RemainderData σ hσ}
    (hR : ∀ X, IsPoly L j X → ∃ K : Activity σ hσ X, K.toFun = R X) :
    ∀ X, IsPoly L i X → ∃ K : Activity σ hσ X, K.toFun = relabelRemainder L i j R X := by
  intro X hX
  obtain ⟨K, hK⟩ := hR _ (isPoly_blockAtLayer hL hX)
  refine ⟨K.pullLayer hX.2, ?_⟩
  funext φ
  change K.toFun (layerFieldEquiv hX.2 j φ) = _
  rw [hK]
  simp only [relabelRemainder, dif_pos hX]

end ConformalPhi4.BMS
