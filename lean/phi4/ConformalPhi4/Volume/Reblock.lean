import ConformalPhi4.Volume.Reindex

/-! B9 with different labels on the two sides of the lift. -/
open Finset
namespace ConformalPhi4.Volume.Reindex
noncomputable section
open Cluster Polymer Extraction Reblock Classical

variable {ι ι' κ κ' R S : Type*} [CommRing R] [CommRing S]
  {T : ι → ι → Prop} {T' : ι' → ι' → Prop}
  {V : κ → κ → Prop} {V' : κ' → κ' → Prop}
  {Λ : Finset ι} {q : ι → κ} {q' : ι' → κ'} {f : ι → ι'} {g : κ → κ'}

def fineMap (f : ι → ι') := Sum.map (image f) f

lemma cl_image (he : ∀ x, q' (f x) = g (q x)) (a : Finset ι ⊕ ι) :
    cl q' (fineMap f a) = (cl q a).image g := by
  cases a with
  | inl X =>
    change (X.image f).image q' = (X.image q).image g
    rw [image_image,image_image]
    exact image_congr fun x _ => he x
  | inr x =>
    change {q' (f x)} = ({q x} : Finset κ).image g
    rw [he,image_singleton]

lemma occ_image (f : ι → ι') (C : Finset (Finset ι ⊕ ι)) :
    occ (C.image (fineMap f)) = (occ C).image f := by
  rw [fineMap,occ,left,right,union_image,occ,image_union]

lemma ok_image (hf : Function.Injective f)
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
    {C : Finset (Finset ι ⊕ ι)} (hc : C ⊆ (polys Λ).disjSum Λ) :
    Ok T' (C.image (fineMap f)) ↔ Ok T C := by
  have hs : ∀ Y ∈ C.toLeft, Y ⊆ Λ := fun Y hy =>
    (mem_polys.mp (inl_mem_disjSum.mp (hc (mem_toLeft.mp hy)))).1
  rw [fineMap,Ok,left,right,compatible hf ht hs,union_image,disjoint_image hf]
  rfl

lemma units_image (hg : Function.Injective g) (he : ∀ x, q' (f x) = g (q x))
    (Λ : Finset ι) (Z : Finset κ) :
    units q' (Λ.image f) (Z.image g) = (units q Λ Z).image f := by
  rw [units,filter_image,units]
  exact congrArg _ (filter_congr fun x _ => by simp [he,mem_image,hg.eq_iff])

lemma wgt_image (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ x, q' (f x) = g (q x))
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
    (E : R → S) (v : ι' → S) (K : Finset ι' → R) (p : ι' → R)
    {C : Finset (Finset ι ⊕ ι)} (hc : C ⊆ (polys Λ).disjSum Λ) :
    wgt q' T' (Λ.image f) E v K p (C.image (fineMap f)) =
      wgt q T Λ E (v ∘ f) (K ∘ image f) (p ∘ f) C := by
  have hs : supp (cl q') (C.image (fineMap f)) = (supp (cl q) C).image g :=
    support (fun a _ => cl_image he a)
  unfold wgt
  rw [if_congr (ok_image hf ht hc) rfl rfl,hs,units_image hg he,occ_image,
    ← image_sdiff _ _ hf,fineMap,left,right,prod_image (image_injective hf).injOn,
    prod_image hf.injOn,Extraction.wt,prod_image hf.injOn]
  rfl

theorem fluct (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ x, q' (f x) = g (q x))
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
    (hv : ∀ x ∈ Λ.image q, ∀ y ∈ Λ.image q, V' (g x) (g y) ↔ V x y)
    (E : R → S) (v : ι' → S) (K : Finset ι' → R) (p : ι' → R) (Z : Finset κ) :
    𝒮 q' T' V' (Λ.image f) E v K p (Z.image g) =
      𝒮 q T V Λ E (v ∘ f) (K ∘ image f) (p ∘ f) Z := by
  have hs (a) (ha : a ∈ (polys Λ).disjSum Λ) : cl q a ⊆ Λ.image q := by
    cases a with
    | inl X => exact image_subset_image (mem_polys.mp (inl_mem_disjSum.mp ha)).1
    | inr x => exact singleton_subset_iff.mpr (mem_image_of_mem _ (inr_mem_disjSum.mp ha))
  have hi : Function.Injective (fineMap f) := sum_inj (image_injective hf) hf
  unfold 𝒮
  rw [polys_image,disj,← fineMap,Reindex.act hg hv hi (fun a _ => cl_image he a) hs]
  unfold Extraction.act
  exact sum_congr rfl fun C hc => wgt_image hf hg he ht _ _ _ _
    (mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1)

/-- A B9 target only sees the fibres of its own blocks. -/
theorem restrict_fluct (q : ι → κ) (T : ι → ι → Prop) (V : κ → κ → Prop)
    (Λ Λ' : Finset ι) (E : R → S) (v : ι → S) (K : Finset ι → R) (p : ι → R) (Z : Finset κ)
    (he : ∀ i, q i ∈ Z → (i ∈ Λ ↔ i ∈ Λ')) :
    𝒮 q T V Λ E v K p Z = 𝒮 q T V Λ' E v K p Z := by
  refine Step.act_local ?_ (fun _ _ _ => rfl) ?_
  · intro x
    cases x with
    | inl X =>
      simp only [inl_mem_disjSum,mem_polys,cl,Sum.elim_inl]
      constructor
      · rintro ⟨⟨hX,hn⟩,hs⟩
        exact ⟨⟨fun i hi => (he i (hs (mem_image_of_mem q hi))).mp (hX hi),hn⟩,hs⟩
      · rintro ⟨⟨hX,hn⟩,hs⟩
        exact ⟨⟨fun i hi => (he i (hs (mem_image_of_mem q hi))).mpr (hX hi),hn⟩,hs⟩
    | inr i =>
      simp only [inr_mem_disjSum,cl,Sum.elim_inr,singleton_subset_iff]
      exact and_congr_left (he i)
  intro C _ _ _ hs
  have hu : units q Λ Z = units q Λ' Z := by
    ext i
    rw [units,units,mem_filter,mem_filter]
    exact and_congr_left (he i)
  rw [wgt,wgt,hs,hu]

end
end ConformalPhi4.Volume.Reindex
