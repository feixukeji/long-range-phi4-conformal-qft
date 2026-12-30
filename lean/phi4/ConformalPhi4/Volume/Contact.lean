import ConformalPhi4.Volume.Collect

/-! Exact contact correction. No separation of the anchors is assumed. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Cluster Polymer Extraction Ins Classical
variable {ι μ : Type} {T : ι → ι → Prop} {T' : μ → μ → Prop} {B X Y Λ : Finset ι}
  {v : ι → ℂ} {K w : Finset ι → ℂ}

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

lemma join_image {f : ι → μ} (hf : Function.Injective f)
    (ht : ∀ x ∈ X, ∀ y ∈ X, T' (f x) (f y) ↔ T x y)
    {v' : μ → ℂ} {K' w' : Finset μ → ℂ}
    (hb : B ⊆ X) (hv : ∀ i ∈ X, v' (f i) = v i)
    (hk : ∀ Y ⊆ X, K' (Y.image f) = K Y) (hw : ∀ Y ⊆ X, w' (Y.image f) = w Y) :
    joinAt T' (B.image f) v' K' w' (X.image f) = joinAt T B v K w X := by
  unfold joinAt
  rw [powerset_image,sum_image (image_injective hf).injOn]
  refine sum_congr rfl fun Y hy => ?_
  have hs := mem_powerset.mp hy
  simp only [fill_image hf ht hb hs hv hk,Reindex.apart ht hs hb,hw Y hs]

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
    simp only [mem_union,mem_sdiff]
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
end ConformalPhi4.Volume
