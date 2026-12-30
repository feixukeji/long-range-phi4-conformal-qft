import ConformalPhi4.BMSActivity

/-! Change a level label while preserving the normalized Sobolev coordinates. -/

open Finset

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

/-- A change of the level label that keeps the normalized block position. -/
def blockAtLayer (j : ℕ) (x : Blk) : Blk := ⟨j, x.pos⟩

open Classical in
/-- Relabeling a single-level block set preserves the index set up to equivalence. -/
def layerBlockEquiv {X : Finset Blk} {i : ℕ} (hX : ∀ x ∈ X, x.lev = i) (j : ℕ) :
    X ≃ ↥(X.image (blockAtLayer j)) where
  toFun x := ⟨blockAtLayer j x.val, mem_image_of_mem _ x.property⟩
  invFun y := ⟨blockAtLayer i y.val, by
    obtain ⟨x, hx, heq⟩ := mem_image.1 y.property
    have hpos := congrArg Blk.pos heq
    have hlev := hX x hx
    exact (show x = blockAtLayer i y.val from Blk.ext hlev hpos) ▸ hx⟩
  left_inv x := Subtype.ext (Blk.ext (hX x.val x.property).symm rfl)
  right_inv y := by
    apply Subtype.ext
    change blockAtLayer j (blockAtLayer i y.val) = y.val
    obtain ⟨x, hx, heq⟩ := mem_image.1 y.property
    have hlev : j = y.val.lev := congrArg Blk.lev heq
    exact Blk.ext hlev rfl

open Classical in
/-- The field spaces before and after relabeling are linearly isometric. -/
noncomputable def layerFieldEquiv {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {i : ℕ}
    (hX : ∀ x ∈ X, x.lev = i) (j : ℕ) : Field σ hσ X ≃ₗᵢ[ℝ] Field σ hσ (X.image (blockAtLayer j)) := by
  let Y := X.image (blockAtLayer j)
  let e := layerBlockEquiv hX j
  let f (φ : Field σ hσ X) : Field σ hσ Y := ⟨WithLp.toLp 2 (fun y : Y => φ.val.ofLp (e.symm y)), by
    refine ⟨?_, ⟨fun y => fieldTrace φ (e.symm y), ?_, ?_⟩⟩
    · intro y a
      exact φ.property.1 (e.symm y) a
    · intro y a
      exact (fieldHasTraces φ).1 (e.symm y) a
    · intro y y' a z hz hz'
      exact (fieldHasTraces φ).2 (e.symm y) (e.symm y') a z hz hz'⟩
  let g (φ : Field σ hσ Y) : Field σ hσ X := ⟨WithLp.toLp 2 (fun x : X => φ.val.ofLp (e x)), by
    refine ⟨?_, ⟨fun x => fieldTrace φ (e x), ?_, ?_⟩⟩
    · intro x a
      exact φ.property.1 (e x) a
    · intro x a
      exact (fieldHasTraces φ).1 (e x) a
    · intro x x' a z hz hz'
      exact (fieldHasTraces φ).2 (e x) (e x') a z hz hz'⟩
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := ?_ }
  · intro φ
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext x
    change φ.val.ofLp (e.symm (e x)) = φ.val.ofLp x
    have heq (a b : X) (hab : a = b) : HEq (φ.val.ofLp a) (φ.val.ofLp b) := by
      subst b
      rfl
    exact eq_of_heq (heq _ _ (e.symm_apply_apply x))
  · intro φ
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext y
    change φ.val.ofLp (e (e.symm y)) = φ.val.ofLp y
    have heq (a b : Y) (hab : a = b) : HEq (φ.val.ofLp a) (φ.val.ofLp b) := by
      subst b
      rfl
    exact eq_of_heq (heq _ _ (e.apply_symm_apply y))
  · intro φ
    change ‖(f φ).val‖ = ‖φ.val‖
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

open Classical in
/-- Relabeling commutes with restriction of a smooth field in normalized coordinates. -/
theorem layerFieldEquiv_restrictSmooth {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {i : ℕ}
    (hX : ∀ x ∈ X, x.lev = i) (j : ℕ) (φ : Sm) :
    layerFieldEquiv (hσ := hσ) hX j (restrictSmooth σ hσ X φ) =
      restrictSmooth σ hσ (X.image (blockAtLayer j)) φ := rfl

end ConformalPhi4.BMS
