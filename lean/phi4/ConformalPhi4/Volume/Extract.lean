import ConformalPhi4.Volume.Reindex

/-! Localizing B11 and transporting the finite sum. The full extracted
uncovered weight is evaluated before restricting the list of small sets.
This keeps contributions to a block from small sets crossing the patch. -/
open Finset
namespace ConformalPhi4.Volume.Reindex
noncomputable section
open Cluster Polymer Extraction Classical

variable {ι κ R : Type*} [CommRing R]
  {T : ι → ι → Prop} {V : κ → κ → Prop} {f : ι → κ} {X : Finset ι}

def contribution (T : ι → ι → Prop) (w w' : ι → R) (K : Finset ι → R)
    (F G : Finset ι → ι → R) (S : Finset (Finset ι)) (C : Finset (Finset ι ⊕ Finset ι)) :=
  if Valid T C then
    wt w' (supp (Sum.elim id id) C \ U C.toLeft) *
    (∏ Y ∈ C.toLeft, Kt T w K F S Y) *
    ∏ W ∈ C.toRight, (wt (G W) (W \ U C.toLeft) - 1)
  else 0

def extract (T : ι → ι → Prop) (w w' : ι → R) (K : Finset ι → R)
    (F G : Finset ι → ι → R) (S : Finset (Finset ι)) (X : Finset ι) :=
  Extraction.act T (Sum.elim id id) ((polys X).disjSum S) (contribution T w w' K F G S) X

theorem restrict_extract {Λ : Finset ι} (hx : X ⊆ Λ) (w : ι → R)
    (K : Finset ι → R) (F G : Finset ι → ι → R) (S : Finset (Finset ι)) :
    extr T Λ w K F G S X = extract T w (newW w F S) K F G (S.filter (· ⊆ X)) X := by
  refine Step.act_local ?_ (fun _ _ _ => rfl) ?_
  · intro a
    cases a with
    | inl Y =>
      simp only [inl_mem_disjSum,mem_polys,Sum.elim_inl,id_eq]
      exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.trans hx,h.1.2⟩,h.2⟩⟩
    | inr W => simp only [inr_mem_disjSum,mem_filter,Sum.elim_inr,id_eq,and_assoc,and_self]
  intro C _ _ hc _
  rw [term,contribution]
  split
  swap
  · rfl
  have he (Y) (hy : Y ∈ C.toLeft) : Kt T w K F S Y = Kt T w K F (S.filter (· ⊆ X)) Y := by
    have hs : Y ⊆ X := hc _ (mem_toLeft.mp hy)
    rw [Kt,Kt]
    refine congrArg (fun a => K Y - wt w Y * a) ?_
    unfold Jp
    refine Step.act_local ?_ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    intro W
    rw [mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans hs⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [prod_congr (rfl : C.toLeft = C.toLeft) he]

def pull (f : ι → κ) (F : Finset κ → κ → R) (Y : Finset ι) (x : ι) :=
  F (Y.image f) (f x)

variable (hf : Function.Injective f)
  (ht : ∀ x ∈ X, ∀ y ∈ X, V (f x) (f y) ↔ T x y)
  {S : Finset (Finset ι)} (hs : ∀ Y ∈ S, Y ⊆ X)
include hf ht hs

lemma jp_image (F : Finset κ → κ → R) (Y : Finset ι) :
    Jp V F (S.image (image f)) (Y.image f) = Jp T (pull f F) S Y := by
  unfold Jp
  rw [Reindex.act hf ht (image_injective hf) (fun _ _ => rfl) hs]
  simp only [prod_image (image_injective hf).injOn,wt,prod_image hf.injOn,pull]
  rfl

lemma kt_image (w : κ → R) (K : Finset κ → R) (F : Finset κ → κ → R) (Y : Finset ι) :
    Kt V w K F (S.image (image f)) (Y.image f) =
      Kt T (w ∘ f) (K ∘ image f) (pull f F) S Y := by
  rw [Kt,Kt,jp_image hf ht hs,wt,prod_image hf.injOn]; rfl

lemma valid_image {C : Finset (Finset ι ⊕ Finset ι)} (hc : C ⊆ (polys X).disjSum S) :
    Valid V (C.image (Sum.map (image f) (image f))) ↔ Valid T C := by
  have hy (Y) (hY : Y ∈ C.toLeft) : Y ⊆ X :=
    (mem_polys.mp (inl_mem_disjSum.mp (hc (mem_toLeft.mp hY)))).1
  have hw (W) (hW : W ∈ C.toRight) : W ⊆ X := hs W (inr_mem_disjSum.mp (hc (mem_toRight.mp hW)))
  have hu : U C.toLeft ⊆ X := by
    intro x hx
    obtain ⟨Y,hY,hxY⟩ := mem_U.mp hx
    exact hy Y hY hxY
  rw [Valid,Valid,left,right,compatible hf ht hy,union_image,forall_mem_image]
  exact and_congr_right fun _ => forall_congr' fun W => forall_congr' fun hW =>
    not_congr (apart ht hu (hw W hW))

lemma contribution_image (w w' : κ → R) (K : Finset κ → R) (F G : Finset κ → κ → R)
    {C : Finset (Finset ι ⊕ Finset ι)} (hc : C ⊆ (polys X).disjSum S) :
    contribution V w w' K F G (S.image (image f)) (C.image (Sum.map (image f) (image f))) =
      contribution T (w ∘ f) (w' ∘ f) (K ∘ image f) (pull f F) (pull f G) S C := by
  have he : supp (Sum.elim id id) (C.image (Sum.map (image f) (image f))) =
      (supp (Sum.elim id id) C).image f := support (fun x _ => by cases x <;> rfl)
  unfold contribution
  rw [if_congr (valid_image hf ht hs hc) rfl rfl,he,left,right,union_image,
    ← image_sdiff _ _ hf,prod_image (image_injective hf).injOn,
    prod_image (image_injective hf).injOn]
  simp only [kt_image hf ht hs,wt,← image_sdiff _ _ hf,prod_image hf.injOn,pull]
  rfl

theorem extract_image (w w' : κ → R) (K : Finset κ → R) (F G : Finset κ → κ → R) :
    extract V w w' K F G (S.image (image f)) (X.image f) =
      extract T (w ∘ f) (w' ∘ f) (K ∘ image f) (pull f F) (pull f G) S X := by
  have he (a : Finset ι ⊕ Finset ι) :
      Sum.elim id id (Sum.map (image f) (image f) a) = (Sum.elim id id a).image f := by
    cases a <;> rfl
  have hu (a) (ha : a ∈ (polys X).disjSum S) : Sum.elim id id a ⊆ X := by
    cases a with
    | inl Y => exact (mem_polys.mp (inl_mem_disjSum.mp ha)).1
    | inr W => exact hs _ (inr_mem_disjSum.mp ha)
  unfold extract
  rw [polys_image,disj,Reindex.act hf ht (sum_inj (image_injective hf) (image_injective hf))
    (fun a _ => he a) hu]
  unfold Extraction.act
  exact sum_congr rfl fun C hc => contribution_image hf ht hs _ _ _ _ _
    (mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1)


omit hf ht hs in
theorem extract_congr {w w' v v' : ι → R} {K J : Finset ι → R}
    {F F' G G' : Finset ι → ι → R} (hw : ∀ x ∈ X, w x = w' x)
    (hv : ∀ x ∈ X, v x = v' x) (hk : ∀ Y ⊆ X, K Y = J Y)
    (hF : ∀ W ∈ S, ∀ i ∈ W, F W i = F' W i) (hG : ∀ W ∈ S, ∀ i ∈ W, G W i = G' W i) :
    extract T w v K F G S X = extract T w' v' J F' G' S X := by
  have hj (Y) : Jp T F S Y = Jp T F' S Y := by
    unfold Jp Extraction.act
    refine sum_congr rfl fun B hb => prod_congr rfl fun W hW => ?_
    have hm := mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1 hW
    exact congrArg (· - 1) (prod_congr rfl (hF W hm))
  unfold extract Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have he := (mem_filter.mp hc).2
  have hsub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1
  rw [contribution,contribution]
  split
  swap
  · rfl
  congr 1
  · congr 1
    · exact prod_congr rfl (fun x hx => hv x (he ▸ (mem_sdiff.mp hx).1))
    refine prod_congr rfl fun Y hy => ?_
    have hy' := (mem_polys.mp (inl_mem_disjSum.mp (hsub (mem_toLeft.mp hy)))).1
    have hwt : wt w Y = wt w' Y := prod_congr rfl (fun x hx => hw _ (hy' hx))
    rw [Kt,Kt,hk _ hy',hwt,hj]
  refine prod_congr rfl fun W hw => congrArg (· - 1) (prod_congr rfl fun i hi => ?_)
  exact hG W (inr_mem_disjSum.mp (hsub (mem_toRight.mp hw))) i (mem_sdiff.mp hi).1

end
end ConformalPhi4.Volume.Reindex
