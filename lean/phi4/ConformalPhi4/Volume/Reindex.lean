import ConformalPhi4.Volume.Torus

/-! Reindexing the connected sums on an embedded patch. The labels on the
two sides can have different types. Contact is compared only on the patch. -/
open Finset
namespace ConformalPhi4.Volume.Reindex
noncomputable section
open Cluster Polymer Extraction Reblock Classical

variable {ι κ α β α' β' R : Type*}

section
variable [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']

omit [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] in
theorem sum_inj {f : α → α'} {g : β → β'} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (Sum.map f g) := by
  rintro (x|x) (y|y) h <;> simp_all only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
    Sum.inr.injEq,hf.eq_iff,hg.eq_iff,reduceCtorEq]

omit [DecidableEq α] [DecidableEq β] in
theorem disj (f : α → α') (g : β → β') (A : Finset α) (B : Finset β) :
    (A.image f).disjSum (B.image g) = (A.disjSum B).image (Sum.map f g) := by
  ext x
  cases x <;> simp [mem_image,Sum.exists]

omit [DecidableEq α] [DecidableEq β] in
theorem left (f : α → α') (g : β → β') (S : Finset (α ⊕ β)) :
    (S.image (Sum.map f g)).toLeft = S.toLeft.image f := by
  ext x
  simp [mem_image,Sum.exists]

omit [DecidableEq α] [DecidableEq β] in
theorem right (f : α → α') (g : β → β') (S : Finset (α ⊕ β)) :
    (S.image (Sum.map f g)).toRight = S.toRight.image g := by
  ext x
  simp [mem_image,Sum.exists]

omit [DecidableEq α] in
theorem conn {r : α → α → Prop} {t : β → β → Prop} {f : α → β}
    (hf : Function.Injective f) {S : Finset α}
    (ht : ∀ x ∈ S, ∀ y ∈ S, t (f x) (f y) ↔ r x y) :
    Conn t (S.image f) ↔ Conn r S := by
  constructor
  · intro h
    refine ⟨image_nonempty.mp h.1,fun A ha hn hc => image_injective hf ?_⟩
    refine h.2 _ (image_subset_image ha) (hn.image _) ?_
    intro x hx y hy hy'
    obtain ⟨x,hxA,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hyS,rfl⟩ := mem_image.mp hy
    exact fun hxy => hc _ hxA _ hyS (fun h => hy' (mem_image_of_mem _ h))
      ((ht x (ha hxA) y hyS).mp hxy)
  intro h
  have hh := conn_map h f (S := t) (fun x hx y hy => (ht x hx y hy).mpr)
  convert hh using 1
  congr!

end

variable {T : ι → ι → Prop} {T' : κ → κ → Prop} {f : ι → κ}
  {Λ : Finset ι} [CommRing R]

lemma polys_image (f : ι → κ) (Λ : Finset ι) :
    polys (Λ.image f) = (polys Λ).image (image f) := by
  unfold polys
  rw [powerset_image,filter_image]
  exact congrArg _ (filter_congr fun _ _ => image_nonempty)

lemma union_image (f : ι → κ) (A : Finset (Finset ι)) :
    U (A.image (image f)) = (U A).image f := by
  rw [U,image_biUnion,U,biUnion_image]; rfl

lemma apart (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
    {X Y : Finset ι} (hx : X ⊆ Λ) (hy : Y ⊆ Λ) :
    Apart T' (X.image f) (Y.image f) ↔ Apart T X Y := by
  simp only [Apart,forall_mem_image]
  exact forall_congr' fun x => forall_congr' fun hx' =>
    forall_congr' fun y => forall_congr' fun hy' => not_congr (ht x (hx hx') y (hy hy'))

lemma compatible (hf : Function.Injective f)
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
    {A : Finset (Finset ι)} (ha : ∀ X ∈ A, X ⊆ Λ) :
    PW (Apart T') id (A.image (image f)) ↔ PW (Apart T) id A := by
  simp only [PW,forall_mem_image,ne_eq,(image_injective hf).eq_iff,id_eq]
  exact forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun y => forall_congr' fun hy => forall_congr' fun _ =>
      apart ht (ha x hx) (ha y hy)

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
lemma support {s : α → Finset ι} {s' : β → Finset κ} {g : α → β}
    {S : Finset α} (hs : ∀ x ∈ S, s' (g x) = (s x).image f) :
    supp s' (S.image g) = (supp s S).image f := by
  rw [supp,supp,image_biUnion,biUnion_image]
  exact biUnion_congr rfl hs

/-- Sum over exactly the clusters whose union is Z. -/
theorem act (hf : Function.Injective f)
    (ht : ∀ x ∈ Λ, ∀ y ∈ Λ, T' (f x) (f y) ↔ T x y)
    {s : α → Finset ι} {s' : β → Finset κ} {g : α → β}
    (hg : Function.Injective g) {S : Finset α} (hs : ∀ x ∈ S, s' (g x) = (s x).image f)
    (hsub : ∀ x ∈ S, s x ⊆ Λ) (Φ : Finset β → R) (Z : Finset ι) :
    Extraction.act T' s' (S.image g) Φ (Z.image f) =
      Extraction.act T s S (fun C => Φ (C.image g)) Z := by
  have ht' (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      tch T' s' (g x) (g y) ↔ tch T s x y := by
    rw [tch,tch,hs x hx,hs y hy,hg.eq_iff,apart ht (hsub x hx) (hsub y hy)]
  unfold Extraction.act
  rw [powerset_image,filter_image,filter_image,sum_image (image_injective hg).injOn]
  refine sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [mem_filter,mem_powerset]
  by_cases hc : C ⊆ S
  · rw [support (f := f) (s := s) (s' := s') (g := g) (S := C) (fun x hx => hs x (hc hx)),
      (image_injective hf).eq_iff,
      conn (r := tch T s) hg (fun x hx y hy => ht' x (hc hx) y (hc hy))]
  · simp [hc]

end
end ConformalPhi4.Volume.Reindex
