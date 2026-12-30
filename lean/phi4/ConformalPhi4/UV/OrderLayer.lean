import ConformalPhi4.UV.Order
import ConformalPhi4.BMSLayerRemainders

/-! 重新标号不改变任意阶场喷射范数，也保持 sharp 方向连续性。 -/
open Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {d : ℕ}
section
variable {X : Finset Blk} {i : ℕ} (hX : ∀ x ∈ X, x.lev = i) (j : ℕ)
local notation "Y" => X.image (blockAtLayer j)
local notation "T" => layerFieldEquiv (hσ := hσ) hX j

theorem layerFieldEquiv_fieldJet (h : ℝ) {K : Field σ hσ Y → ℂ} (hK : ContDiff ℝ d K)
    (φ : Field σ hσ X) : fieldJet d h (K ∘ T) φ = fieldJet d h K (T φ) := by
  unfold fieldJet
  apply sum_congr rfl
  intro n hn
  have hn' : n ≤ d := by have := mem_range.1 hn; omega
  let A := (T).toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv : iteratedFDeriv ℝ n (K ∘ T) φ =
      (iteratedFDeriv ℝ n K (T φ)).compContinuousLinearMap (fun _ => A) :=
    A.iteratedFDeriv_comp_right hK φ (by exact_mod_cast hn')
  rw [hderiv]
  change _ * sharp _ ((iteratedFDeriv ℝ n K (T φ)).compContinuousLinearMap
    (fun _ => (T).toContinuousLinearEquiv.toContinuousLinearMap)) = _
  rw [layerFieldEquiv_sharp]

theorem layerFieldEquiv_fieldNorm (h κ : ℝ) {K : Field σ hσ Y → ℂ} (hK : ContDiff ℝ d K) :
    fieldNorm d h κ (K ∘ T) = fieldNorm d h κ K := by
  unfold fieldNorm
  calc
    _ = ⨆ φ : Field σ hσ X, fieldJet d h K (T φ) / ENNReal.ofReal (largeReg κ (T φ)) := by
      apply iSup_congr
      intro φ
      rw [layerFieldEquiv_fieldJet hX j h hK, layerFieldEquiv_largeReg hX j κ]
    _ = _ := (T).surjective.iSup_comp (fun φ : Field σ hσ Y =>
      fieldJet d h K φ / ENNReal.ofReal (largeReg κ φ))

theorem layerFieldEquiv_zeroFieldNorm (h : ℝ) {K : Field σ hσ Y → ℂ} (hK : ContDiff ℝ d K) :
    zeroFieldNorm d h (K ∘ T) = zeroFieldNorm d h K := by
  rw [zeroFieldNorm, zeroFieldNorm, layerFieldEquiv_fieldJet hX j h hK, (T).map_zero]

end

variable {L i j : ℕ}

theorem relabelRemainder_globalFieldNorm (hL : 0 < L) (p h κ : ℝ)
    {R : RemainderData σ hσ} (hR : ∀ X, IsPoly L j X → ContDiff ℝ d (R X)) :
    globalFieldNorm d L i p h κ (relabelRemainder L i j R) = globalFieldNorm d L j p h κ R := by
  unfold globalFieldNorm
  apply polymerNorm_blockAtLayer hL
  intro X hX
  have he : relabelRemainder L i j R X = R (X.image (blockAtLayer j)) ∘ layerFieldEquiv hX.2 j := by
    funext φ
    exact dif_pos hX
  rw [he]
  exact layerFieldEquiv_fieldNorm hX.2 j h κ (hR _ (isPoly_blockAtLayer hL hX))

theorem relabelRemainder_globalZeroNorm (hL : 0 < L) (p h : ℝ)
    {R : RemainderData σ hσ} (hR : ∀ X, IsPoly L j X → ContDiff ℝ d (R X)) :
    globalZeroNorm d L i p h (relabelRemainder L i j R) = globalZeroNorm d L j p h R := by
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
    (K : Activity d σ hσ (X.image (blockAtLayer j))) : Activity d σ hσ X := by
  let T := layerFieldEquiv (hσ := hσ) hX j
  let A := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv (n : ℕ) (hn : n ≤ d) (φ : Field σ hσ X) :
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
    (hR : ∀ X, IsPoly L j X → ∃ K : Activity d σ hσ X, K.toFun = R X) :
    ∀ X, IsPoly L i X → ∃ K : Activity d σ hσ X, K.toFun = relabelRemainder L i j R X := by
  intro X hX
  obtain ⟨K, hK⟩ := hR _ (isPoly_blockAtLayer hL hX)
  refine ⟨K.pullLayer hX.2, ?_⟩
  funext φ
  change K.toFun (layerFieldEquiv hX.2 j φ) = _
  rw [hK]
  simp only [relabelRemainder, dif_pos hX]

end
end ConformalPhi4.BMS.Order
