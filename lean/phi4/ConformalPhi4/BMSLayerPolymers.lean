import ConformalPhi4.BMSLayerFields

/-! Polymer sums in normalized coordinates are invariant under a change of layer. -/

open Finset
open scoped ENNReal

namespace ConformalPhi4.BMS

open Flow Tiling Cluster ConformalPhi4.Lattice
open Classical

theorem blockAtLayer_injOn {X : Finset Blk} {i : ℕ} (hX : ∀ x ∈ X, x.lev = i)
    (j : ℕ) : Set.InjOn (blockAtLayer j) (↑X : Set Blk) := by
  intro x hx y hy h
  have hp := congrArg Blk.pos h
  exact Blk.ext ((hX x hx).trans (hX y hy).symm) hp

theorem isPoly_blockAtLayer {L i j : ℕ} {X : Finset Blk} (hL : 0 < L)
    (hX : IsPoly L i X) : IsPoly L j (X.image (blockAtLayer j)) := by
  let r (x y : Blk) := Touch x.pos y.pos
  have hc : Conn r X := ActBound.conn_congr (fun x hx y hy _ ht => by
    have he (a : Blk) (ha : a ∈ X) : blockAtLayer i a = a := Blk.ext (hX.2 a ha).symm rfl
    rw [← he x hx, ← he y hy] at ht
    exact (tch_same hL i x.pos y.pos).1 ht) hX.1
  have himage : Conn r (X.image (blockAtLayer j)) :=
    Step.conn_image (T := r) (q := blockAtLayer j) (fun _ _ h => h) hc
  have hlevel (y : Blk) (hy : y ∈ X.image (blockAtLayer j)) : y.lev = j := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rfl
  refine ⟨ActBound.conn_congr (fun x hx y hy _ ht => ?_) himage, hlevel⟩
  have he (a : Blk) (ha : a ∈ X.image (blockAtLayer j)) : blockAtLayer j a = a :=
    Blk.ext (hlevel a ha).symm rfl
  rw [← he x hx, ← he y hy]
  exact (tch_same hL j x.pos y.pos).2 ht

theorem image_blockAtLayer_image {X : Finset Blk} {i : ℕ} (hX : ∀ x ∈ X, x.lev = i)
    (j : ℕ) : (X.image (blockAtLayer j)).image (blockAtLayer i) = X := by
  rw [image_image]
  have h : X.image (blockAtLayer i ∘ blockAtLayer j) = X.image id :=
    image_congr (fun x hx => Blk.ext (hX x hx).symm rfl)
  rw [h, image_id]

def blockLayerEquiv (i j : ℕ) : {x : Blk // x.lev = i} ≃ {x : Blk // x.lev = j} where
  toFun x := ⟨blockAtLayer j x.val, rfl⟩
  invFun y := ⟨blockAtLayer i y.val, rfl⟩
  left_inv x := Subtype.ext (Blk.ext x.property.symm rfl)
  right_inv y := Subtype.ext (Blk.ext y.property.symm rfl)

/-- Every polymer containing a fixed block is relabeled by keeping all its positions. -/
noncomputable def rootedPolymerLayerEquiv {L i j : ℕ} (hL : 0 < L) (x : {x : Blk // x.lev = i}) :
    {X : Finset Blk // IsPoly L i X ∧ x.val ∈ X} ≃
      {Y : Finset Blk // IsPoly L j Y ∧ (blockLayerEquiv i j x).val ∈ Y} where
  toFun X := ⟨X.val.image (blockAtLayer j), isPoly_blockAtLayer hL X.property.1,
    mem_image_of_mem _ X.property.2⟩
  invFun Y := ⟨Y.val.image (blockAtLayer i), isPoly_blockAtLayer hL Y.property.1, by
    have hm := mem_image_of_mem (blockAtLayer i) Y.property.2
    exact (show blockAtLayer i (blockLayerEquiv i j x).val = x.val from
      Blk.ext x.property.symm rfl) ▸ hm⟩
  left_inv X := Subtype.ext (image_blockAtLayer_image X.property.1.2 j)
  right_inv Y := Subtype.ext (image_blockAtLayer_image Y.property.1.2 i)

theorem polymerNorm_blockAtLayer {L i j : ℕ} (hL : 0 < L) (p : ℝ)
    {n n' : Finset Blk → ℝ≥0∞}
    (h : ∀ X, IsPoly L i X → n X = n' (X.image (blockAtLayer j))) :
    polymerNorm L i p n = polymerNorm L j p n' := by
  unfold polymerNorm
  rw [← (blockLayerEquiv i j).surjective.iSup_comp]
  congr 1
  funext x
  rw [← (rootedPolymerLayerEquiv (j := j) hL x).tsum_eq]
  apply tsum_congr
  intro Z
  change polymerWeight L p Z.val * n Z.val =
    polymerWeight L p (Z.val.image (blockAtLayer j)) * n' (Z.val.image (blockAtLayer j))
  have hc := card_image_of_injOn (blockAtLayer_injOn Z.property.1.2 j)
  rw [h Z.val Z.property.1]
  simp only [polymerWeight, hc]

end ConformalPhi4.BMS
