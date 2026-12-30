import ConformalPhi4.Volume.LiftFormula
import ConformalPhi4.Volume.Background
import ConformalPhi4.BMSExtractionSymmetry

/-! Translation of the two coordinates in the extraction formula. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Tiling BMS Classical

def offset (t : Grid) : E3 := fun i => t i
def stretch (L : ℕ) (t : Grid) : Grid := fun i => t i * L

variable {a L σ : ℕ} {t : Grid} {W X : Finset Blk} {l : Blk}

lemma translate_up (h : 0 < L) (t : Grid) (x : Blk) :
    up (L := L) (translateBlock (stretch L t) x) = translateBlock t (up (L := L) x) := by
  refine Blk.ext rfl ?_
  funext i
  simp only [translateBlock,up,ConformalPhi4.Lattice.par,Pi.add_apply,stretch]
  rw [add_right_comm,Int.add_mul_ediv_right _ _ (by omega : (L:ℤ) ≠ 0)]

lemma translate_fibre (h : 0 < L) (t : Grid) (X : Finset Blk) (l : Blk) :
    ((X.image (translateBlock (stretch L t))).filter
      (fun x => up (L := L) x = translateBlock t l)) =
      (X.filter (fun x => up (L := L) x = l)).image (translateBlock (stretch L t)) := by
  rw [filter_image]
  have inj : Function.Injective (translateBlock t) := (blockTranslation t).injective
  simp only [translate_up h,inj.eq_iff]

lemma translate_small (h : 0 < L) (t : Grid) (hX : IsPoly L 0 X) (hc : X.card ≤ 8) :
    IsPoly L 0 (X.image (translateBlock t)) := by
  obtain ⟨x,hx⟩ := hX.1.1
  have hm : X ∈ sm L x := (mem_sm_iff h).mpr ⟨by rwa [hX.2 x hx],hc,hx⟩
  have h' := mem_image_of_mem (fun Y : Finset Blk => Y.image (translateBlock t)) hm
  rw [sm_translate h] at h'
  simpa only [translateBlock,hX.2 x hx] using ((mem_sm_iff h).mp h').1

lemma translate_clos_mem (ho : Odd L) (t : Grid) (hx : X ∈ FSp.clos L W) :
    X.image (translateBlock (stretch L t)) ∈ FSp.clos L (W.image (translateBlock t)) := by
  obtain ⟨_,hp,hn,rfl⟩ := mem_filter.mp hx
  have he : (X.image (translateBlock (stretch L t))).image (up (L := L)) =
      (X.image (up (L := L))).image (translateBlock t) := by
    rw [image_image,image_image]
    exact image_congr (fun x _ => translate_up ho.pos t x)
  have hp' := translate_small ho.pos (stretch L t) hp hn
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hp',card_image_le.trans hn,he⟩
  rw [← he]
  have hlev : ∀ y ∈ (X.image (translateBlock (stretch L t))).image (up (L := L)),
      y.lev = 0+1 := by
    intro y hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
    exact congrArg (· + 1) (hp'.2 x hx')
  exact fun x hx' => (mem_kids ho hlev).mpr (mem_image_of_mem _ hx')

theorem translate_clos (ho : Odd L) (t : Grid) (W : Finset Blk) :
    FSp.clos L (W.image (translateBlock t)) =
    (FSp.clos L W).image (fun X => X.image (translateBlock (stretch L t))) := by
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun _ hx => translate_clos_mem ho t hx)
  intro X hx
  have h := translate_clos_mem ho (-t) hx
  have h₁ : translateBlock (-t) ∘ translateBlock t = id := funext (blockTranslation t).left_inv
  have h₂ : translateBlock (stretch L t) ∘ translateBlock (stretch L (-t)) = id := by
    rw [show stretch L (-t) = -stretch L t by ext i; simp [stretch]]
    exact funext (blockTranslation (stretch L t)).right_inv
  rw [image_image,h₁,image_id] at h
  exact mem_image.mpr ⟨_,h,by rw [image_image,h₂,image_id]⟩

lemma translate_cb (t : Grid) (x : Blk) (y : E3) :
    y + offset t ∈ cb (translateBlock t x) ↔ y ∈ cb x := by
  simp only [cb,Set.mem_ofPred_eq,translateBlock,Pi.add_apply,Int.cast_add,offset]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma translate_pair (t : Grid) (W : Finset Blk) (x y : E3) :
    (x + offset t,y + offset t) ∈ tX (W.image (translateBlock t)) ↔ (x,y) ∈ tX W := by
  have inj : Function.Injective (translateBlock t) := (blockTranslation t).injective
  simp only [tX,Set.mem_ofPred_eq,exists_mem_image,forall_mem_image,translate_cb,inj.eq_iff]

lemma translate_region {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Grid) {S U : Set E3} (hs : MeasurableSet S) (hu : MeasurableSet U)
    (he : ∀ y, y + offset t ∈ U ↔ y ∈ S) (f g : E3 → E)
    (hf : ∀ y ∈ S, f (y + offset t) = g y) :
    (∫ y in U, f y) = ∫ y in S, g y := by
  rw [← integral_indicator hu,← integral_indicator hs,← integral_add_right_eq_self _ (offset t)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem ((he y).mpr hy),Set.indicator_of_mem hy,hf y hy]
    · rw [Set.indicator_of_notMem (mt (he y).mp hy),Set.indicator_of_notMem hy]

lemma translate_block_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Grid) (l : Blk) {f g : E3 → E}
    (hf : ∀ y ∈ cb l, f (y + offset t) = g y) :
    (∫ y in cb (translateBlock t l), f y) = ∫ y in cb l, g y :=
  translate_region t (cb_meas _) (cb_meas _) (translate_cb t l) f g hf

theorem translate_section (t : Grid) (L : ℕ) (d : ℝ) (C : Cov) (p : ℕ)
    (W : Finset Blk) (x : E3) :
    covarianceSection L d C p (W.image (translateBlock t)) (x + offset t) =
      covarianceSection L d C p W x := by
  unfold covarianceSection
  refine translate_region t ((measurable_const.prodMk measurable_id) (tX_meas W))
    ((measurable_const.prodMk measurable_id) (tX_meas _)) (translate_pair t W x) _ _ ?_
  intro y _
  rw [add_sub_add_right_eq_sub]

lemma value_smooth (hσ : 2 ≤ σ) (s : Sm) {y : E3} (hy : y ∈ cb l) :
    blockValue (restrictSmooth σ hσ {l} s) y = (s : E3 → ℝ) y := by
  rw [blockValue, trace_restrictSmooth _ _ _ (cb_sub_cube hy)]
  change (pa 0 s : E3 → ℝ) y = _
  rw [pa_zero]

lemma partial_smooth (hσ : 2 ≤ σ) (s : Sm) {y : E3} (ν : Fin 3) (hy : y ∈ cb l) :
    blockPartial (restrictSmooth σ hσ {l} s) ν y = (pd ν s : E3 → ℝ) y := by
  rw [blockPartial, trace_restrictSmooth _ _ _ (cb_sub_cube hy), pa_single]

end
end ConformalPhi4.Volume
