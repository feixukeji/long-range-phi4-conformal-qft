import ConformalPhi4.BMSLayerRemainders

/-! 同一规范坐标系下，重标记与平移、反射交换。 -/

open Finset
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Cluster ConformalPhi4.Lattice Classical

variable {σ : ℕ} {hσ : 2 ≤ σ} {L i j : ℕ} {X : Finset Blk}

private theorem poly_image (hL : 0 < L) (hX : IsPoly L i X) (b : Blk → Blk)
    (hl : ∀ x, (b x).lev = x.lev)
    (ht : ∀ x y, Touch x.pos y.pos → Touch (b x).pos (b y).pos) :
    IsPoly L i (X.image b) := by
  let r (x y : Blk) := Touch x.pos y.pos
  have hc : Conn r X := ActBound.conn_congr (fun x hx y hy _ h => by
    have he (a : Blk) (ha : a ∈ X) : blockAtLayer i a = a := Blk.ext (hX.2 a ha).symm rfl
    rw [← he x hx, ← he y hy] at h
    exact (tch_same hL i x.pos y.pos).1 h) hX.1
  have him : Conn r (X.image b) := Step.conn_image ht hc
  have hlev (y : Blk) (hy : y ∈ X.image b) : y.lev = i := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (hl _).trans (hX.2 _ hx)
  refine ⟨ActBound.conn_congr (fun x hx y hy _ h => ?_) him, hlev⟩
  have he (a : Blk) (ha : a ∈ X.image b) : blockAtLayer i a = a :=
    Blk.ext (hlev a ha).symm rfl
  rw [← he x hx, ← he y hy]
  exact (tch_same hL i x.pos y.pos).2 h

private theorem transport {R : RemainderData σ hσ} (hL : 0 < L) (hX : IsPoly L i X)
    (b : Blk → Blk) (T : E3 → E3) (s : MultiIndex → ℝ)
    (hc : ∀ k x, blockAtLayer k (b x) = b (blockAtLayer k x))
    (hY : IsPoly L i (X.image b))
    (hs : ∀ Z, IsPoly L j Z → ∀ φ ψ, RelatedFields b T s φ ψ → R (Z.image b) ψ = R Z φ)
    (φ : Field σ hσ X) (ψ : Field σ hσ (X.image b)) (hr : RelatedFields b T s φ ψ) :
    relabelRemainder L i j R (X.image b) ψ = relabelRemainder L i j R X φ := by
  have he : (X.image b).image (blockAtLayer j) = (X.image (blockAtLayer j)).image b := by
    rw [image_image, image_image]
    exact image_congr fun x _ => hc _ _
  have aux (Y : Finset Blk) (hy : Y = (X.image (blockAtLayer j)).image b)
      (χ : Field σ hσ Y) (hχ : RelatedFields b T s (layerFieldEquiv hX.2 j φ) χ) :
      R Y χ = R (X.image (blockAtLayer j)) (layerFieldEquiv hX.2 j φ) := by
    subst Y
    exact hs _ (isPoly_blockAtLayer hL hX) _ _ hχ
  simp only [relabelRemainder, dif_pos hX, dif_pos hY]
  apply aux _ he
  intro x hx a
  let u := (layerBlockEquiv hX.2 j).symm x
  let v := (layerBlockEquiv hY.2 j).symm ⟨b x.val, hx⟩
  have hv : v.val = b u.val := hc i x.val
  have hb : b u.val ∈ X.image b := mem_image_of_mem _ u.property
  have hvs : v = ⟨b u.val, hb⟩ := Subtype.ext hv
  have hm (w : ↥(X.image b)) (hw : w = ⟨b u.val, hb⟩) :
      ((ψ.val.ofLp w).ofLp a : E3 → ℝ) = ((ψ.val.ofLp ⟨b u.val, hb⟩).ofLp a : E3 → ℝ) := by
    subst w
    rfl
  have hcb : cb (b x.val) = cb (b u.val) := by change cb v.val = _; rw [hv]
  change ((ψ.val.ofLp v).ofLp a : E3 → ℝ) =ᵐ[MeasureTheory.volume.restrict (cb (b x.val))]
      fun z => s a.val * (φ.val.ofLp u).ofLp a (T z)
  rw [hm v hvs, hcb]
  exact hr u hb a

theorem RemainderSymmetry.relabel {R : RemainderData σ hσ} (hR : RemainderSymmetry L j R)
    (hL : 0 < L) : RemainderSymmetry L i (relabelRemainder L i j R) := by
  constructor
  · intro X hX φ
    simp only [relabelRemainder, dif_pos hX, map_neg, hR.even _ (isPoly_blockAtLayer hL hX)]
  · intro X hX y
    refine transport hL hX _ _ _ (fun _ _ => rfl)
      (poly_image hL hX _ (fun _ => rfl) ?_) (fun Z hZ => hR.translation Z hZ y)
    intro x z h k
    simpa [translateBlock] using h k
  · intro X hX d
    refine transport hL hX _ _ _ (fun _ _ => rfl)
      (poly_image hL hX _ (fun _ => rfl) ?_) (fun Z hZ => hR.reflection Z hZ d)
    intro x z h k
    by_cases hd : k = d
    · subst k
      simp only [reflectBlock, if_true]
      rw [neg_sub_neg, abs_sub_comm]
      exact h d
    · simpa [reflectBlock, hd] using h k

theorem RemainderClass.smooth {R : RemainderData σ hσ} {h κ t : ℝ}
    (hR : RemainderClass L j h κ t R) (X : Finset Blk) (hX : IsPoly L j X) :
    ContDiff ℝ 9 (R X) := by
  obtain ⟨A,hA⟩ := hR.regular X hX
  exact hA ▸ A.smooth

theorem RemainderClass.relabel {R : RemainderData σ hσ} {h κ t : ℝ}
    (hR : RemainderClass L j h κ t R) (hL : 0 < L) :
    RemainderClass L i h κ t (relabelRemainder L i j R) := by
  refine ⟨relabelRemainder_supported _, hR.symmetry.relabel hL, relabelRemainder_regular hL hR.regular,
    ?_, ?_, ?_⟩
  · intro X φ
    by_cases hX : IsPoly L i X <;> simp [relabelRemainder, hX, hR.real]
  · rw [relabelRemainder_globalFieldNorm hL _ _ _ hR.smooth]
    exact hR.field
  · rw [relabelRemainder_globalZeroNorm hL _ _ hR.smooth]
    exact hR.zeroField

end ConformalPhi4.BMS
