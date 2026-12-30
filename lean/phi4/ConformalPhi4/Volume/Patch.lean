import ConformalPhi4.Volume.Chart
import ConformalPhi4.Volume.Reblock
import ConformalPhi4.Volume.Extract

/-! Reindexing a lifted patch and its full preimage. A section outside
the patch is used for injectivity alone. No graph embedding is required there. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Tiling Cluster Polymer Extraction Reblock Classical

local instance (priority := high) patchEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)} {f : Site a → Grid}

def extend (X : Finset (Site a)) (f : Site a → Grid) (x : Site a) :=
  if x ∈ X then f x else rep x

theorem Lift.extend (h : Lift X f) :
    Lift X (Volume.extend X f) ∧ ∀ x, reduce a (Volume.extend X f x) = x := by
  have he (x) : reduce a (Volume.extend X f x) = x := by
    by_cases hx : x ∈ X
    · rw [Volume.extend,if_pos hx,h.sectionOn _ hx]
    rw [Volume.extend,if_neg hx,reduce_rep]
  refine ⟨⟨fun x _ => he x,?_⟩,he⟩
  intro x hx y hy ht
  rw [Volume.extend,Volume.extend,if_pos hx,if_pos hy]
  exact h.edges x hx y hy ht

def upper (f : Site a → Grid) := block 1 ∘ f
def lower (L : ℕ) (f : Site a → Grid) := block 0 ∘ childLift L f

omit [NeZero a] in
theorem up_lower (f : Site a → Grid) (x : Site (a*L)) :
    up (L := L) (lower L f x) = upper f (parent a L x) := Blk.ext rfl (par_childLift f x)

omit [NeZero a] in
lemma upper_inj (he : ∀ x, reduce a (f x) = x) : Function.Injective (upper f) := by
  intro x y h
  rw [← he x,← he y]
  exact congrArg _ (congrArg Blk.pos h)

theorem lower_inj (he : ∀ x, reduce a (f x) = x) : Function.Injective (lower L f) := by
  have h (x : Site (a*L)) : reduce (a*L) (lower L f x).pos = x := by
    have hl : Lift {parent a L x} f := by
      refine ⟨fun i _ => he i,?_⟩
      intro i hi j hj _
      rw [mem_singleton.mp hi,mem_singleton.mp hj]
      exact ConformalPhi4.Lattice.touch_refl _
    exact child_section hl (mem_child_chart.mpr (mem_singleton_self _))
  intro x y e
  exact (h x).symm.trans ((congrArg (fun z : Blk => reduce (a*L) z.pos) e).trans (h y))

omit [NeZero a] [NeZero L] in
lemma upper_level (f : Site a → Grid) (X : Finset (Site a)) :
    ∀ z ∈ X.image (upper f), z.lev = 0+1 := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  rfl

omit [NeZero a] [NeZero L] in
lemma Lift.upper_contact (h : Lift X f) (hL : 1 ≤ L) :
    ∀ x ∈ X, ∀ y ∈ X, Tch L (upper f x) (upper f y) ↔ Adj x y :=
  fun _ hx _ hy => (tch_same hL 1 _ _).trans (h.adj_iff hx hy).symm

theorem Lift.lower_contact (h : Lift X f) (ha : 3 ≤ a) (ho : Odd L) (hL : 1 < L) :
    ∀ x ∈ Volume.children L X, ∀ y ∈ Volume.children L X,
      Tch L (lower L f x) (lower L f y) ↔ Adj x y :=
  fun _ hx _ hy => (tch_same hL.le 0 _ _).trans ((h.children ha ho hL).adj_iff hx hy).symm

omit [NeZero L] in
theorem Lift.small_sets (h : Lift X f) (he : ∀ x, reduce a (f x) = x) (hL : 1 ≤ L) :
    (SmA L (nb (X.image (upper f)))).filter (· ⊆ X.image (upper f)) =
      ((small a).filter (· ⊆ X)).image (image (upper f)) := by
  have h₁ : (SmA L (nb (X.image (upper f)))).filter (· ⊆ X.image (upper f)) =
      SmA L (X.image (upper f)) := by
    ext W
    rw [mem_filter,mem_SmA,mem_SmA]
    exact ⟨fun hw => ⟨hw.2,hw.1.2⟩,fun hw => ⟨⟨hw.1.trans (self_nb _),hw.2⟩,hw.1⟩⟩
  rw [h₁,SmA,powerset_image,filter_image]
  apply congrArg (image (image (upper f)))
  ext W
  simp only [mem_filter,mem_powerset,small,subset_univ,true_and]
  by_cases hw : W ⊆ X
  · rw [Reindex.conn (upper_inj he) (r := Adj)
      (fun x hx y hy => h.upper_contact hL x (hw hx) y (hw hy)),
      card_image_of_injective _ (upper_inj he),and_comm]
  simp [hw]

theorem Lift.fluctuation (h : Lift X f) (he : ∀ x, reduce a (f x) = x)
    (ha : 3 ≤ a) (ho : Odd L) (hL : 1 < L)
    {R S : Type*} [CommRing R] [CommRing S] (E : R → S)
    (v : Blk → S) (K : Finset Blk → R) (p : Blk → R) (Y : Finset (Site a)) (hy : Y ⊆ X) :
    𝒮 (up (L := L)) (Tch L) (Tch L) (kids L (nb (X.image (upper f))))
        E v K p (Y.image (upper f)) =
      𝒮 (parent a L) Adj Adj univ E (v ∘ lower L f) (K ∘ image (lower L f)) (p ∘ lower L f) Y := by
  have hv : ∀ x ∈ (Volume.children L X).image (parent a L), ∀ y ∈ (Volume.children L X).image (parent a L),
      Tch L (upper f x) (upper f y) ↔ Adj x y := by
    rw [parent_children]; exact h.upper_contact hL.le
  have hh := Reindex.fluct (lower_inj he) (upper_inj he) (up_lower f)
    (h.lower_contact ha ho hL) hv E v K p Y
  have hc : (Volume.children L X).image (lower L f) = kids L (X.image (upper f)) :=
    children_kids ho h
  rw [hc] at hh
  refine (Reindex.restrict_fluct _ _ _ _ (kids L (X.image (upper f))) _ _ _ _ _ ?_).trans
    (hh.trans (Reindex.restrict_fluct _ _ _ _ _ _ _ _ _ _ ?_))
  · intro i hi
    have hi' := image_subset_image (f := upper f) hy hi
    rw [mem_kids ho (nb_lev (upper_level _ _)),mem_kids ho (upper_level _ _)]
    exact iff_of_true (self_nb _ hi') hi'
  · intro i hi
    exact iff_of_true (mem_child_chart.mpr (hy hi)) (mem_univ _)

end
end ConformalPhi4.Volume
