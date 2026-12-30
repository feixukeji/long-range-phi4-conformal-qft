import ConformalPhi4.WardCollapseCost

/-! Collection in the presence of a fixed hole. The finite algebra is
shared with Volume.Collect and Volume.Contact. No periodic assumptions
are needed for these identities. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Fill
noncomputable section
open Cluster Polymer Extraction Ins Classical
set_option maxHeartbeats 1100000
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
      have h : i ∈ Z → i ∉ Y := fun hi => (Finset.mem_sdiff.mp (hZ hi)).2
      simp only [Finset.mem_sdiff,mem_union]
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
  exact (Finset.mem_sdiff.mp (ht (Finset.mem_sdiff.mpr ⟨hi,hh⟩))).1

lemma unit_congr {v' : ι → ℂ} {K' : Finset ι → ℂ}
    (hv : ∀ i ∈ X, v i = v' i) (hk : ∀ Y ⊆ X, K Y = K' Y) (B : Finset ι) :
    unitA T X v K B X = unitA T X v' K' B X := by
  refine sum_congr rfl fun C hc => congrArg₂ (· * ·) (prod_congr rfl fun i hi => hv i ?_)
    (prod_congr rfl fun Y hy => hk Y ((mem_fams.mp (mem_filter.mp (mem_filter.mp hc).1).1).1 Y hy))
  rw [← (mem_filter.mp hc).2]; exact mem_union_left _ (Finset.mem_sdiff.mp hi).1


def joinAt (T : ι → ι → Prop) (B : Finset ι) (v : ι → ℂ) (K w : Finset ι → ℂ)
    (X : Finset ι) :=
  ∑ Y ∈ X.powerset, (if Apart T Y B then 0 else w Y) * fill T B v K Y X

lemma join_eq (hx : X ⊆ Λ) (B : Finset ι) (v : ι → ℂ) (K w : Finset ι → ℂ) :
    mergeAt T Λ B v K (fun Y => if Apart T Y B then 0 else w Y) X = joinAt T B v K w X :=
  collect hx _ _ _ _

lemma join_contains (h : joinAt T B v K w X ≠ 0) : B ⊆ X :=
  (mergeAt_support (show mergeAt T X B v K (fun Y => if Apart T Y B then 0 else w Y) X ≠ 0
    by rw [join_eq subset_rfl]; exact h)).1

lemma join_congr {v' : ι → ℂ} {K' w' : Finset ι → ℂ}
    (hv : ∀ i ∈ X, v i = v' i) (hk : ∀ Y ⊆ X, K Y = K' Y) (hw : ∀ Y ⊆ X, w Y = w' Y)
    (B : Finset ι) :
    joinAt T B v K w X = joinAt T B v' K' w' X := by
  refine sum_congr rfl fun Y hy => ?_
  rw [hw Y (mem_powerset.mp hy)]
  refine congrArg (_ * ·) (unit_congr (fun i hi => hv i (sdiff_subset hi)) ?_ _)
  intro Z hz
  simp only [outside,hk Z (hz.trans sdiff_subset)]

lemma attach_conn (hs : ∀ x y, T x y → T y x) (hb : Conn T B)
    {C : Finset (Finset ι)} (ht : ∀ Y ∈ C, ¬ Apart T B Y)
    (hc : ∀ Y ∈ C, Conn T Y) : Conn T (B ∪ U C) := by
  rw [show B ∪ U C = supp id (insert B C) by rw [supp,biUnion_insert]; rfl]
  refine Step.conn_supp ⟨insert_nonempty _ _,fun S hS hn hcl => ?_⟩ fun Y hY => ?_
  · have he : B ∈ S := by
      by_contra he
      obtain ⟨Y,hY⟩ := hn
      rcases mem_insert.mp (hS hY) with rfl|hY'
      · exact he hY
      exact hcl Y hY B (mem_insert_self ..) he (Or.inr fun h => ht Y hY' (apart_symm hs h))
    refine Subset.antisymm hS fun Y hY => ?_
    rcases mem_insert.mp hY with rfl|hY
    · exact he
    exact by_contra fun h => hcl B he Y (mem_insert_of_mem hY) h (Or.inr (ht _ hY))
  rcases mem_insert.mp hY with rfl|hY
  · exact hb
  exact hc Y hY

lemma unit_conn (hs : ∀ x y, T x y → T y x) (hb : Conn T B)
    (hk : ∀ Y, K Y ≠ 0 → Conn T Y) (h : unitA T Λ v K B X ≠ 0) : Conn T X := by
  obtain ⟨C,hC,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hf,rfl⟩ := mem_filter.mp hC
  exact attach_conn hs hb (mem_filter.mp hf).2 fun Y hY =>
    hk Y fun hh => right_ne_zero_of_mul hv (prod_eq_zero hY hh)

lemma join_conn (hs : ∀ x y, T x y → T y x) (hb : Conn T B)
    (hk : ∀ Y, K Y ≠ 0 → Conn T Y) (hw : ∀ Y, w Y ≠ 0 → Conn T Y)
    (h : joinAt T B v K w X ≠ 0) : Conn T X := by
  obtain ⟨Y,hY,hy⟩ := exists_ne_zero_of_sum_ne_zero h
  have ht : ¬ Apart T Y B := fun ht => left_ne_zero_of_mul hy (if_pos ht)
  have hc := hw Y (by simpa [ht] using left_ne_zero_of_mul hy)
  have hz : fill T B v K Y X ≠ 0 := right_ne_zero_of_mul hy
  obtain ⟨C,hC,hv⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨hf,he⟩ := mem_filter.mp hC
  have hX : X = B ∪ U (insert Y C) := by
    have hx := union_sdiff_of_subset (mem_powerset.mp hY)
    rw [← he] at hx
    rw [← hx,U,U,biUnion_insert]
    change Y ∪ (B \ Y ∪ U C) = B ∪ (Y ∪ U C)
    ext i
    simp only [mem_union,Finset.mem_sdiff]
    tauto
  rw [hX]
  refine attach_conn hs hb ?_ ?_
  · intro Z hZ hA
    rcases mem_insert.mp hZ with rfl|hZ
    · exact ht (apart_symm hs hA)
    exact (mem_filter.mp hf).2 Z hZ fun i hi => hA i (sdiff_subset hi)
  intro Z hZ
  rcases mem_insert.mp hZ with rfl|hZ
  · exact hc
  refine hk _ fun h0 => right_ne_zero_of_mul hv (prod_eq_zero hZ ?_)
  simp [outside,h0]

theorem contact_split (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
    (hb : B ⊆ Λ) (v : ι → ℂ) (K w : Finset ι → ℂ) :
    insertOne T Λ v K w = insertTwo T Λ v K (unitA T Λ v K B) w +
      insertOne T Λ v K (joinAt T B v K w) := by
  rw [lemma_9_5_b hr hs hb,← mergeAt_eq hr hs hb v K (fun Y => if Apart T Y B then 0 else w Y)]
  have he : insertOne T Λ v K (mergeAt T Λ B v K (fun Y => if Apart T Y B then 0 else w Y)) =
      insertOne T Λ v K (joinAt T B v K w) :=
    sum_congr rfl fun X hx => congrArg (· * _) (join_eq (mem_powerset.mp hx) B v K w)
  rw [he,sub_add_cancel]


end
end ConformalPhi4.BMS.Fill
