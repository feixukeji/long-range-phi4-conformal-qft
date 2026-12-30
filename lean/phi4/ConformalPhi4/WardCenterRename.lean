import ConformalPhi4.WardCenterFormula

/-! Reindexing the central projection uses a single linear map. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open FSp
variable {y : Blk} {g m : ℂ} {v : ℝ} {e : ℝ}

def toFineLayer (L : ℕ) : Module.End ℝ (RemainderData σ hσ) where
  toFun := relabelRemainder L 0 1
  map_add' f g := by
    funext X φ
    simp only [relabelRemainder,Pi.add_apply]
    split <;> simp
  map_smul' a f := by
    funext X φ
    simp only [relabelRemainder,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

lemma rename_apply (L : ℕ) (f : RemainderData σ hσ) : toFineLayer L f = relabelRemainder L 0 1 f := rfl

lemma base_pure (y : Blk) (g m : ℂ) (v : ℝ) :
    base (hσ := hσ) y g m v = BMS.Unit.pureWeight
      (fun _ φ => Complex.exp (-potential Set.univ g m v φ)) {y} := by
  funext X φ
  by_cases he : X = {y}
  · subst X
    rw [base,if_pos rfl,BMS.Unit.pureWeight,if_pos rfl,prod_singleton,BMS.Unit.cell,
      dif_pos (mem_singleton_self _)]
    rfl
  simp [base,BMS.Unit.pureWeight,he]

lemma rename_atom (ho : Odd L) (j : Wick.Power) :
    toFineLayer L (Wick.atom (hσ := hσ) (up (L := L) Δ₀) 0 j g m v) =
      Wick.atom Δ₀ 0 j g m v := by
  have hy : (up (L := L) Δ₀).lev = 1 := rfl
  have hz : 0 ∈ cube (up (L := L) Δ₀).pos := by rw [origin_parent ho]; exact origin_cube
  rw [rename_apply,Wick.atom_layer hy hz,origin_parent ho]
  rfl

lemma rename_base (ho : Odd L) :
    toFineLayer L (base (hσ := hσ) (up (L := L) Δ₀) g m v) =
      BMS.Unit.pureWeight (fun _ φ => Complex.exp (-potential Set.univ g m v φ)) {Δ₀} := by
  rw [rename_apply,base_layer (by rfl),origin_parent ho,base_pure]
  rfl

lemma rename_cost {F : RemainderData σ hσ}
    (ho : Odd L) (hr : ∀ X, IsPoly L 1 X → Regular (F X)) (h t κ : ℝ) :
    globalFieldNorm L 0 0 h κ (toFineLayer L F) = globalFieldNorm L 1 0 h κ F ∧
    globalZeroNorm L 0 0 t (toFineLayer L F) = globalZeroNorm L 1 0 t F := by
  have hs (X) (hx : IsPoly L 1 X) := (hr X hx).fixed.smooth 0
  exact ⟨relabelRemainder_globalFieldNorm ho.pos _ _ _ hs,
    relabelRemainder_globalZeroNorm ho.pos _ _ hs⟩


theorem rename_smooth {F : RemainderData σ hσ} (ho : Odd L)
    (hr : ∀ X, Regular (toFineLayer L F X)) (X) (hx : IsPoly L 1 X) :
    ContDiff ℝ 9 (F X) := by
  have ht (Y) (hy : IsPoly L 0 Y) : ContDiff ℝ 9 (F (Y.image (blockAtLayer 1))) := by
    let T := layerFieldEquiv (hσ := hσ) hy.2 1
    have he : toFineLayer L F Y ∘ T.symm = F (Y.image (blockAtLayer 1)) := by
      funext φ
      rw [Function.comp_apply,rename_apply,relabelRemainder,dif_pos hy,T.apply_symm_apply]
    rw [← he]
    exact ((hr Y).fixed.smooth 0).comp T.symm.contDiff
  have hh := ht _ (isPoly_blockAtLayer (j := 0) ho.pos hx)
  rw [image_blockAtLayer_image hx.2 0] at hh
  exact hh

end
end ConformalPhi4.BMS.Projection
