import ConformalPhi4.Volume.LiftFormula

/-! Locality of all arguments of the concrete finite step. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Tiling BMS Reblock Extraction Classical

variable {L : ℕ} {Z : Finset Blk} {γ : Measure Sm}
  {K H : Finset Blk → Sm → ℂ} {p r : Blk → Sm → ℂ}
  {v w : Blk → ℂ} {F G : Finset Blk → Blk → ℂ} {E B : Blk → ℂ}

theorem finiteStep_congr (ho : Odd L) (hz : ∀ z ∈ Z, z.lev = 0+1)
    (hv : ∀ x, up (L := L) x ∈ Z → v x = w x)
    (hk : ∀ Y, (∀ x ∈ Y, up (L := L) x ∈ Z) → K Y = H Y)
    (hp : ∀ x, up (L := L) x ∈ Z → p x = r x)
    (hf : ∀ l ∈ Z, ∀ W ∈ sm L l, F W l = G W l)
    (he : ∀ l ∈ Z, E l = B l) :
    BMS.finiteStep L γ (nb Z) v K p F E Z = BMS.finiteStep L γ (nb Z) w H r G B Z := by
  rw [finiteStep_local ho hz v F E (H := H) (r := r)
    (fun Y hy => hk Y fun x hx => (mem_kids ho hz).mp (hy hx))
    (fun x hx => hp x ((mem_kids ho hz).mp hx))]
  have hb : ∀ l ∈ Z, blockedWeight L (kids L (nb Z)) v l =
      blockedWeight L (kids L (nb Z)) w l :=
    fun l hl => prod_congr rfl fun x hx => hv x ((mem_filter.mp hx).2.symm ▸ hl)
  have hc (W) (hw : W ∈ (SmA L (nb Z)).filter (· ⊆ Z)) (l) (hl : l ∈ W) :
      F W l = G W l := by
    have hm := (mem_filter.mp hw).2 hl
    apply hf l hm W
    rw [← filter_small ho.pos hz hm]
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,hl⟩
  unfold BMS.finiteStep
  dsimp only
  rw [image_kids ho (nb_lev hz),Reindex.restrict_extract (self_nb _),
    Reindex.restrict_extract (self_nb _)]
  refine congrArg₂ (· * ·) (congrArg Inv.inv (prod_congr rfl
    (fun l hl => congrArg Complex.exp (he l hl)))) ?_
  refine Reindex.extract_congr hb ?_ ?_
    (fun W hw l hl => congrArg Complex.exp (hc W hw l hl))
    (fun W hw l hl => congrArg Complex.exp (congrArg Neg.neg (hc W hw l hl)))
  · intro l hl
    rw [newW,newW,hb l hl,filter_small ho.pos hz hl]
    exact congrArg (_ * ·) (prod_congr rfl (fun W hw => congrArg Complex.exp (hf l hl W hw)))
  intro Y hy
  unfold fluctStep 𝒮 Extraction.act
  refine sum_congr rfl fun C hC => ?_
  rw [wgt,wgt,(mem_filter.mp hC).2]
  split
  · refine congrArg (_ * ·) (prod_congr rfl fun x hx => ?_)
    exact hv _ (hy (mem_filter.mp (mem_sdiff.mp hx).1).2)
  rfl

end
end ConformalPhi4.Volume
