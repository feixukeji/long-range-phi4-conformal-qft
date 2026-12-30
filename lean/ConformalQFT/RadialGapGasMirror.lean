import ConformalQFT.RadialGapSourceMirror

/-! Reflection of the contact term and of the infinite-volume terminal
gas. The reindexing of the terminal series does not require a rearrangement
of the two sums. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open BMS.Mirror Cluster Polymer Extraction Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {i : Fin 3} {B X : Finset Blk}
    {σ : ℕ} {hσ : 2 ≤ σ} {k k' w w' : Data A}
local notation "mx" => Mirror.mirror i

lemma mergeAt_map (i : Fin 3) (L : ℕ) (X B : Finset Blk) {v v' : Blk → ℂ}
    {K K' u u' : Finset Blk → ℂ} (hv : ∀ l, v' (reflectBlock i l) = v l)
    (hk : ∀ Y, K' (Mirror.mirror i Y) = K Y) (hu : ∀ Y, u' (Mirror.mirror i Y) = u Y) :
    Ins.mergeAt (Tch L) (Mirror.mirror i X) (Mirror.mirror i B) v' K' u' (Mirror.mirror i X) =
      Ins.mergeAt (Tch L) X B v K u X := by
  rw [Ins.mergeAt, Ins.mergeAt, powerset_image, sum_image (injX i).injOn]
  refine sum_congr rfl fun Y _ => ?_
  rw [hu, Mirror.sdiff, Mirror.sdiff, powerset_image, filter_image, sum_image (injX i).injOn]
  refine congrArg (u Y * ·) (sum_congr (filter_congr fun Z _ => ?_) fun Z _ => ?_)
  · rw [← image_union]
    exact (injX i).eq_iff
  exact unit_map i L _ _ _ hv fun W => by rw [Ins.outside, Ins.outside, apart, hk]

lemma outside_map (i : Fin 3) (L : ℕ) (Λ X : Finset Blk) {v : Blk → ℂ}
    {K : Finset Blk → ℂ} (hv : ∀ l, v (reflectBlock i l) = v l)
    (hk : ∀ Y, K (Mirror.mirror i Y) = K Y) :
    Ins.gOut (Tch L) (Mirror.mirror i Λ) v K (Mirror.mirror i X) = Ins.gOut (Tch L) Λ v K X := by
  have he : fams (Tch L) (Mirror.mirror i Λ) =
      (fams (Tch L) Λ).image (image (Mirror.mirror i)) := by
    unfold fams
    rw [powerset_image,powerset_image,filter_image]
    congr 1
    ext S
    simp only [mem_filter,Fam,forall_mem_image,ne_eq,(injX i).eq_iff,apart L]
    simp only [image_nonempty]
  rw [Ins.gOut,Ins.gOut,he,filter_image,sum_image (image_injective (injX i)).injOn]
  refine sum_congr (filter_congr fun S _ => by simp only [forall_mem_image,apart]) fun S _ => ?_
  rw [union_map,← image_union,Mirror.sdiff,prod_image (inj i).injOn,prod_image (injX i).injOn]
  simp only [hv,hk]

lemma center_box (r : ℕ) : Initial.boxAt 0 r = Limit.blocks r := by
  have hz : Initial.nearest 0 = 0 := by
    funext i
    norm_num [Initial.nearest, Int.floor_eq_iff]
  rw [Initial.boxAt,hz,show translateBlock 0 = id by funext x; simp [translateBlock], image_id]
  rfl

lemma blocks_mirror (i : Fin 3) (r : ℕ) : Mirror.mirror i (Limit.blocks r) = Limit.blocks r := by
  have h (x : Blk) (hx : x ∈ Limit.blocks r) : reflectBlock i x ∈ Limit.blocks r := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h₀ := Limit.mem_blocks.mp (show Volume.block 0 u ∈ Limit.blocks r from mem_image_of_mem _ hu)
    refine Limit.mem_blocks.mpr fun a => ?_
    by_cases ha : a = i <;> simpa [reflectBlock,Volume.block,ha] using h₀ a
  exact Subset.antisymm (image_subset_iff.mpr h) fun x hx => mem_image.mpr ⟨_,h _ hx,twice i x⟩

lemma rel_zero (i : Fin 3) (X Y : Finset Blk) :
    Rel i (0 : BMS.Field σ hσ X) (0 : BMS.Field σ hσ Y) := by
  have he : reflectSmooth i 0 = 0 := by ext x; rfl
  have h := Rel.smooth (σ := σ) (hσ := hσ) i X Y 0
  rw [he, map_zero, map_zero] at h
  exact h

lemma potential_fixed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    Matches i (Limit.potentialAt A g m n) (Limit.potentialAt A g m n) :=
  fun _ _ _ h => h.potential_eq _ _ _

lemma read_match (h : Matches i k k') {φ : BMS.Field A.S.rg.σ A.S.rg.hσ X}
    {ψ : BMS.Field A.S.rg.σ A.S.rg.hσ (mx X)} (hr : Rel i φ ψ) (Y : Finset Blk) :
    Limit.readAt A k' ψ (mx Y) = Limit.readAt A k φ Y := by
  unfold Limit.readAt
  by_cases hy : Y ⊆ X
  · rw [dif_pos (image_subset_image hy),dif_pos hy]
    exact h _ _ _ (hr.restrict _ _)
  have hn : ¬ mx Y ⊆ mx X := fun h => hy fun l hl => (Mirror.mem i l X).mp (h (mem_image_of_mem _ hl))
  rw [dif_neg hn, dif_neg hy]

lemma read_potential (g m : ℝ) (n : ℕ) {φ : BMS.Field A.S.rg.σ A.S.rg.hσ X}
    {ψ : BMS.Field A.S.rg.σ A.S.rg.hσ (mx X)} (hr : Rel i φ ψ) (l : Blk) :
    Complex.exp (-Limit.readAt A (Limit.potentialAt A g m n) ψ {reflectBlock i l}) =
      Complex.exp (-Limit.readAt A (Limit.potentialAt A g m n) φ {l}) := by
  rw [← image_singleton,read_match (potential_fixed A g m n) hr]

namespace Matches
lemma unit (hc : A.Critical g m) (n : ℕ) (hb : mx B = B) :
    Matches i (Limit.unitMark A g m n B) (Limit.unitMark A g m n B) := by
  intro X φ ψ h
  unfold Limit.unitMark
  conv_lhs => arg 5; rw [← hb]
  exact unit_map i _ _ _ _ (read_potential (A := A) _ _ _ h) (read_match (bulk hc n) h)

lemma contact (hc : A.Critical g m) (n : ℕ) (hb : mx B = B) (h : Matches i k k') :
    Matches i (Limit.contact A g m n B k) (Limit.contact A g m n B k') := by
  intro X φ ψ hr
  unfold Limit.contact
  conv_lhs => arg 3; rw [← hb]
  refine mergeAt_map i _ _ _ (read_potential (A := A) _ _ _ hr) (read_match (bulk hc n) hr) ?_
  intro Y
  have ha : Apart (Tch P.L) (mx Y) B ↔ Apart (Tch P.L) Y B := by
    simpa only [hb] using apart P.L i Y B
  simp only [read_match h hr, ha]

lemma shift (h : Matches i k k') (H : Sm) :
    Matches i (Limit.move A H k) (Limit.move A (reflectSmooth i H) k') :=
  fun X _ _ hr => h X _ _ (hr.add (Rel.smooth i _ _ H))

lemma hole (hc : A.Critical g m) (n : ℕ) (X : Finset Blk) :
    Limit.hole A g m n (mx X) = Limit.hole A g m n X := by
  unfold Limit.hole
  refine congrArg (limUnder atTop) (funext fun r => ?_)
  unfold Limit.boxRatio
  dsimp only
  refine congrArg (· / _) ?_
  have he : reflectSmooth i 0 = 0 := by ext x; rfl
  have hh (u : Data A) (hu : Matches i u u) (Y : Finset Blk) :
      u (mx Y) (restrictSmooth _ _ _ 0) = u Y (restrictSmooth _ _ _ 0) := by
    simpa only [he] using hu Y _ _ (Rel.smooth i _ _ 0)
  conv_lhs => arg 2; rw [← blocks_mirror i r]
  exact outside_map i _ _ _ (fun l => by rw [← image_singleton,hh _ (potential_fixed A g m n)])
    (hh _ (bulk hc n))

def sets (i : Fin 3) : Equiv.Perm (Finset Blk) :=
  Function.Involutive.toPerm (Mirror.mirror i) (fun X => by
    simp [Mirror.mirror, image_image, Function.comp_def])

lemma terminal (hc : A.Critical g m) (n : ℕ) (h : Matches i k k') :
    Limit.terminal A g m n k' = Limit.terminal A g m n k := by
  rw [Limit.terminal,Limit.terminal,← (sets i).tsum_eq]
  refine tsum_congr fun X => ?_
  exact congrArg₂ (· * ·) (h X 0 0 (rel_zero i _ _)) (hole hc n X)

lemma separate (hc : A.Critical g m) (n : ℕ) (h : Matches i k k') (hw : Matches i w w') :
    Limit.separate A g m n k' w' = Limit.separate A g m n k w := by
  rw [Limit.separate,Limit.separate,← (sets i).tsum_eq]
  refine tsum_congr fun Y => ?_
  rw [← (sets i).tsum_eq]
  refine tsum_congr fun X => ?_
  change (if Apart (Tch P.L) (mx Y) (mx X) then w' (mx Y) 0 * k' (mx X) 0 *
    Limit.hole A g m n (mx Y ∪ mx X) else 0) = _
  rw [apart,hw Y _ _ (rel_zero i _ _),h X _ _ (rel_zero i _ _),← image_union,hole hc]

end Matches
end
end ConformalQFT.Radial.Mark
