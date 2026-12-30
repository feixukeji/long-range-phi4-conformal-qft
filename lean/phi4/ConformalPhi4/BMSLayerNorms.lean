import ConformalPhi4.BMSLayerFields

/-! B0 local norms depend on the normalized positions of the blocks. -/

open Finset
open scoped ENNReal

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling
open Classical

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {i : ℕ}
  (hX : ∀ x ∈ X, x.lev = i) (j : ℕ)

local notation "Y" => X.image (blockAtLayer j)
local notation "e" => layerBlockEquiv hX j
local notation "T" => layerFieldEquiv (hσ := hσ) hX j

theorem layerFieldEquiv_trace (φ : Field σ hσ X) (y : Y) (a : {a // a ∈ mi 2}) :
    Set.EqOn (fieldTrace (T φ) y a) (fieldTrace φ ((e).symm y) a) (cube y.val.pos) := by
  apply trace_unique (fieldHasTraces (T φ))
  refine ⟨fun x a => (fieldHasTraces φ).1 ((e).symm x) a, ?_⟩
  intro x x' a z hz hz'
  exact (fieldHasTraces φ).2 ((e).symm x) ((e).symm x') a z hz hz'

theorem layerFieldEquiv_direction (φ : Field σ hσ X) :
    directionNorm σ hσ Y (T φ) = directionNorm σ hσ X φ := by
  have htrace (y : Y) (a : {a // a ∈ mi 2}) :
      traceL y a (T φ) = traceL ((e).symm y) a φ := by
    apply ContinuousMap.ext
    intro z
    exact layerFieldEquiv_trace hX j φ y a z.property
  apply le_antisymm
  · apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
    rintro ⟨y, a⟩ _
    change ‖traceL y a (T φ)‖ ≤ _
    rw [htrace]
    exact Seminorm.le_finset_sup_apply (i := ((e).symm y, a)) (mem_univ _)
      (p := fun xa => (normSeminorm ℝ C(↥(cube xa.1.val.pos), ℝ)).comp (traceL xa.1 xa.2))
      (x := φ)
  · apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
    rintro ⟨x, a⟩ _
    change ‖traceL x a φ‖ ≤ _
    have h := Seminorm.le_finset_sup_apply (i := (e x, a)) (mem_univ _)
      (p := fun ya => (normSeminorm ℝ C(↥(cube ya.1.val.pos), ℝ)).comp (traceL ya.1 ya.2))
      (x := T φ)
    change ‖traceL (e x) a (T φ)‖ ≤ directionNorm σ hσ Y (T φ) at h
    rw [htrace] at h
    exact (congrArg (fun x : X => ‖traceL x a φ‖) ((e).symm_apply_apply x)).symm.trans_le h

theorem layerFieldEquiv_largeReg (κ : ℝ) (φ : Field σ hσ X) : largeReg κ (T φ) = largeReg κ φ := by
  unfold largeReg gradientEnergy
  congr 2
  exact Fintype.sum_equiv (e).symm _ _ (fun _ => rfl)

theorem layerFieldEquiv_sharp {n : ℕ} (D : (Field σ hσ Y) [×n]→L[ℝ] ℂ) :
    sharp (directionNorm σ hσ X) (D.compContinuousLinearMap fun _ => (T).toContinuousLinearEquiv.toContinuousLinearMap) =
      sharp (directionNorm σ hσ Y) D := by
  unfold sharp
  apply le_antisymm
  · refine iSup_le fun v => ?_
    let w (k : Fin n) : {y : Field σ hσ Y // directionNorm σ hσ Y y ≤ 1} :=
      ⟨T (v k).val, by rw [layerFieldEquiv_direction]; exact (v k).property⟩
    exact le_iSup (fun u : Fin n → {y : Field σ hσ Y // directionNorm σ hσ Y y ≤ 1} =>
      ENNReal.ofReal ‖D (fun k => (u k).val)‖) w
  · refine iSup_le fun w => ?_
    let v (k : Fin n) : {x : Field σ hσ X // directionNorm σ hσ X x ≤ 1} :=
      ⟨(T).symm (w k).val, by rw [← layerFieldEquiv_direction hX j, (T).apply_symm_apply]; exact (w k).property⟩
    refine le_trans ?_ (le_iSup _ v)
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change ENNReal.ofReal ‖D (fun k => (w k).val)‖ ≤
      ENNReal.ofReal ‖D (fun k => T ((T).symm (w k).val))‖
    simp only [LinearIsometryEquiv.apply_symm_apply, le_refl]

theorem layerFieldEquiv_fieldJet (h : ℝ) {K : Field σ hσ Y → ℂ} (hK : ContDiff ℝ 9 K)
    (φ : Field σ hσ X) : fieldJet h (K ∘ T) φ = fieldJet h K (T φ) := by
  unfold fieldJet activityJet
  apply sum_congr rfl
  intro n hn
  have hn' : n ≤ 9 := by have := mem_range.1 hn; omega
  let A := (T).toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv : iteratedFDeriv ℝ n (K ∘ T) φ =
      (iteratedFDeriv ℝ n K (T φ)).compContinuousLinearMap (fun _ => A) :=
    A.iteratedFDeriv_comp_right hK φ (by exact_mod_cast hn')
  rw [hderiv]
  change _ * sharp _ ((iteratedFDeriv ℝ n K (T φ)).compContinuousLinearMap
    (fun _ => (T).toContinuousLinearEquiv.toContinuousLinearMap)) = _
  rw [layerFieldEquiv_sharp]

theorem layerFieldEquiv_fieldNorm (h κ : ℝ) {K : Field σ hσ Y → ℂ} (hK : ContDiff ℝ 9 K) :
    fieldNorm h κ (K ∘ T) = fieldNorm h κ K := by
  unfold fieldNorm
  calc
    _ = ⨆ φ : Field σ hσ X, fieldJet h K (T φ) / ENNReal.ofReal (largeReg κ (T φ)) := by
      apply iSup_congr
      intro φ
      rw [layerFieldEquiv_fieldJet hX j h hK, layerFieldEquiv_largeReg hX j κ]
    _ = _ := (T).surjective.iSup_comp (fun φ : Field σ hσ Y =>
      fieldJet h K φ / ENNReal.ofReal (largeReg κ φ))

theorem layerFieldEquiv_zeroFieldNorm (h : ℝ) {K : Field σ hσ Y → ℂ} (hK : ContDiff ℝ 9 K) :
    zeroFieldNorm h (K ∘ T) = zeroFieldNorm h K := by
  rw [zeroFieldNorm, zeroFieldNorm, layerFieldEquiv_fieldJet hX j h hK, (T).map_zero]

end ConformalPhi4.BMS
