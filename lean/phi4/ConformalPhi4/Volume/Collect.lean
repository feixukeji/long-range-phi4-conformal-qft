import ConformalPhi4.Volume.Boundary

/-! Collecting background polymers at an anchor. A fixed inserted polymer
Y removes its occupied sites from the available region. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Cluster Polymer Extraction Ins Classical
variable {ι μ : Type} {T : ι → ι → Prop} {T' : μ → μ → Prop} {B X Y Λ : Finset ι}
  {v : ι → ℂ} {K w : Finset ι → ℂ}

lemma unit_local (hx : X ⊆ Λ) (B : Finset ι) (v : ι → ℂ) (K : Finset ι → ℂ) :
    unitA T Λ v K B X = unitA T X v K B X := by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext C
  simp only [fat,mem_filter,mem_fams]
  refine ⟨fun ⟨⟨⟨_,hc⟩,ht⟩,he⟩ => ⟨⟨⟨?_,hc⟩,ht⟩,he⟩,
    fun ⟨⟨⟨h,hc⟩,ht⟩,he⟩ => ⟨⟨⟨fun Y hy => (h Y hy).trans hx,hc⟩,ht⟩,he⟩⟩
  intro Y hy i hi
  rw [← he]
  exact mem_union_right _ (mem_U.mpr ⟨Y,hy,hi⟩)

lemma unit_contains (h : unitA T Λ v K B X ≠ 0) : B ⊆ X := by
  obtain ⟨C,hC,_⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← (mem_filter.mp hC).2]
  exact subset_union_left

def fill (T : ι → ι → Prop) (B : Finset ι) (v : ι → ℂ) (K : Finset ι → ℂ)
    (Y X : Finset ι) :=
  unitA T (X \ Y) v (outside T Y K) (B \ Y) (X \ Y)

theorem collect (hx : X ⊆ Λ) (B : Finset ι) (v : ι → ℂ) (K w : Finset ι → ℂ) :
    mergeAt T Λ B v K w X = ∑ Y ∈ X.powerset, w Y * fill T B v K Y X := by
  unfold mergeAt
  symm
  refine (sum_congr rfl (g := fun Y => w Y *
    ∑ Z ∈ (Λ \ Y).powerset.filter (fun Z => Y ∪ Z = X),
      unitA T (Λ \ Y) v (outside T Y K) (B \ Y) Z) fun Y hy => ?_).trans
    (sum_subset (powerset_mono.mpr hx) ?_)
  · have he : (Λ \ Y).powerset.filter (fun Z => Y ∪ Z = X) = {X \ Y} := by
      ext Z
      simp only [mem_filter,mem_powerset,mem_singleton]
      refine ⟨fun ⟨hZ,he⟩ => ?_,by rintro rfl; exact ⟨sdiff_subset_sdiff hx subset_rfl,
        union_sdiff_of_subset (mem_powerset.mp hy)⟩⟩
      rw [← he]
      ext i
      have h : i ∈ Z → i ∉ Y := fun hi => (mem_sdiff.mp (hZ hi)).2
      simp only [mem_sdiff,mem_union]
      tauto
    rw [he,sum_singleton,unit_local (sdiff_subset_sdiff hx subset_rfl)]
    rfl
  intro Y _ hn
  refine mul_eq_zero_of_right _ (sum_eq_zero fun Z hz => ?_)
  exact (hn (mem_powerset.mpr ((mem_filter.mp hz).2 ▸ subset_union_left))).elim

lemma fill_contains (h : fill T B v K Y X ≠ 0) (hy : Y ⊆ X) : B ⊆ X := by
  have ht := unit_contains h
  intro i hi
  by_cases hh : i ∈ Y
  · exact hy hh
  exact (mem_sdiff.mp (ht (mem_sdiff.mpr ⟨hi,hh⟩))).1

lemma unit_congr {v' : ι → ℂ} {K' : Finset ι → ℂ}
    (hv : ∀ i ∈ X, v i = v' i) (hk : ∀ Y ⊆ X, K Y = K' Y) (B : Finset ι) :
    unitA T X v K B X = unitA T X v' K' B X := by
  refine sum_congr rfl fun C hc => congrArg₂ (· * ·) (prod_congr rfl fun i hi => hv i ?_)
    (prod_congr rfl fun Y hy => hk Y ((mem_fams.mp (mem_filter.mp (mem_filter.mp hc).1).1).1 Y hy))
  rw [← (mem_filter.mp hc).2]; exact mem_union_left _ (mem_sdiff.mp hi).1

variable {f : ι → μ} (hf : Function.Injective f)
    (ht : ∀ x ∈ X, ∀ y ∈ X, T' (f x) (f y) ↔ T x y)
    {v' : μ → ℂ} {K' : Finset μ → ℂ}

include hf ht in
lemma unit_image (hb : B ⊆ X) (hv : ∀ i ∈ X, v' (f i) = v i)
    (hk : ∀ Y ⊆ X, K' (Y.image f) = K Y) :
    unitA T' (X.image f) v' K' (B.image f) (X.image f) = unitA T X v K B X := by
  unfold unitA fat
  rw [fams_image hf ht,filter_image,filter_image,sum_image (image_injective (image_injective hf)).injOn]
  have he : (fams T X).filter (fun C => ∀ Y ∈ C.image (image f), ¬ Apart T' (B.image f) Y) =
      fat T X B := by
    refine filter_congr fun C hc => ?_
    rw [forall_mem_image]
    exact forall_congr' fun Y => forall_congr' fun hy =>
      not_congr (Reindex.apart ht hb ((mem_fams.mp hc).1 Y hy))
  rw [he]
  refine sum_congr (filter_congr fun C _ => ?_) (fun C hc => ?_)
  · rw [Reindex.union_image,← image_union,(image_injective hf).eq_iff]
  rw [Reindex.union_image,← image_sdiff _ _ hf,prod_image hf.injOn,prod_image (image_injective hf).injOn]
  obtain ⟨hh,_⟩ := mem_filter.mp hc
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => hv _ (hb (mem_sdiff.mp hi).1))
    (prod_congr rfl fun Y hy => hk Y ((mem_fams.mp (mem_filter.mp hh).1).1 Y hy))

include hf ht in
lemma fill_image (hb : B ⊆ X) (hy : Y ⊆ X) (hv : ∀ i ∈ X, v' (f i) = v i)
    (hk : ∀ Y ⊆ X, K' (Y.image f) = K Y) :
    fill T' (B.image f) v' K' (Y.image f) (X.image f) = fill T B v K Y X := by
  unfold fill
  rw [← image_sdiff _ _ hf,← image_sdiff _ _ hf]
  refine unit_image hf (fun x h y h' => ht x (sdiff_subset h) y (sdiff_subset h'))
    (sdiff_subset_sdiff hb subset_rfl) (fun i hi => hv i (sdiff_subset hi)) ?_
  intro Z hz
  have hs := hz.trans (sdiff_subset : X \ Y ⊆ X)
  simp only [outside,Reindex.apart ht hy hs,hk Z hs]

end
end ConformalPhi4.Volume
