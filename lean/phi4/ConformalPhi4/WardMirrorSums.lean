import ConformalPhi4.WardMirrorGeometry
import ConformalPhi4.BMSLayerStep

/-! Reflection of the two connected sums. The finite-set reindexing
uses the same combinatorics as Layers.act_map, with complex weights. -/
open Finset MeasureTheory
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Classical Flow Tiling Cluster Polymer Extraction Reblock Step
open Layers (sum_inj map_disj left_map right_map conn_map)
variable {L : ℕ} {i : Fin 3} {α : Type*} [DecidableEq α]

theorem apart (L : ℕ) (i : Fin 3) (X Y : Finset Blk) :
    Apart (Tch L) (mirror i X) (mirror i Y) ↔ Apart (Tch L) X Y := by
  simp only [Apart, mirror, forall_mem_image, touch L]

theorem pw (L : ℕ) (i : Fin 3) (S : Finset (Finset Blk)) :
    PW (Apart (Tch L)) id (S.image (mirror i)) ↔ PW (Apart (Tch L)) id S := by
  simp only [PW, forall_mem_image, ne_eq, (injX i).eq_iff, id_eq, apart L]

theorem union_map (i : Fin 3) (S : Finset (Finset Blk)) :
    U (S.image (mirror i)) = mirror i (U S) := by
  rw [U, image_biUnion, U, mirror, biUnion_image]
  rfl

theorem supp_map (s : α → Finset Blk) (f : α → α) (hs : ∀ x, s (f x) = mirror i (s x))
    (S : Finset α) : supp s (S.image f) = mirror i (supp s S) := by
  simp only [supp, image_biUnion, hs, mirror, biUnion_image]

theorem act_map {R : Type*} [CommRing R] (L : ℕ)
    (s : α → Finset Blk) (f : α → α) (hf : Function.Injective f)
    (hs : ∀ x, s (f x) = mirror i (s x)) (S : Finset α) (Φ : Finset α → R) (Z : Finset Blk) :
    Extraction.act (Tch L) s (S.image f) Φ (mirror i Z) =
      Extraction.act (Tch L) s S (fun X => Φ (X.image f)) Z := by
  have hr (x y : α) : tch (Tch L) s (f x) (f y) ↔ tch (Tch L) s x y := by
    rw [tch, tch, hs, hs, apart L, hf.eq_iff]
  have hc (A : Finset α) : Conn (tch (Tch L) s) (A.image f) ↔ Conn (tch (Tch L) s) A :=
    conn_map hf hr A
  unfold Extraction.act
  rw [powerset_image, filter_image, filter_image, sum_image (image_injective hf).injOn]
  apply sum_congr _ (fun _ _ => rfl)
  ext A
  simp only [mem_filter, hc, supp_map s f hs, (injX i).eq_iff]

theorem polys_map (i : Fin 3) (X : Finset Blk) :
    polys (mirror i X) = (polys X).image (mirror i) := by
  unfold polys mirror
  rw [powerset_image,filter_image]
  congr 1
  exact filter_congr fun _ _ => image_nonempty

theorem smA_map (L : ℕ) (i : Fin 3) (X : Finset Blk) :
    SmA L (mirror i X) = (SmA L X).image (mirror i) := by
  unfold SmA mirror
  rw [powerset_image,filter_image]
  congr 1
  exact filter_congr fun Y _ => and_congr (conn_map (inj i) (touch L i) Y)
    (by rw [card_image_of_injective _ (inj i)])

theorem sdiff (i : Fin 3) (X Y : Finset Blk) : mirror i X \ mirror i Y = mirror i (X \ Y) :=
  (image_sdiff _ _ (inj i)).symm

theorem map_wt (i : Fin 3) (v : Blk → ℂ) (X : Finset Blk) :
    Extraction.wt v (mirror i X) = Extraction.wt (v ∘ reflectBlock i) X := prod_image (inj i).injOn

def Fm (i : Fin 3) := Sum.map (mirror i) (reflectBlock i)
def Em (i : Fin 3) := Sum.map (mirror i) (mirror i)

theorem cl_map (h : Odd L) (i : Fin 3) (a : Finset Blk ⊕ Blk) :
    cl (up (L := L)) (Fm i a) = mirror i (cl (up (L := L)) a) := by
  cases a with
  | inl X => exact map_up h _ _
  | inr x => simp [cl,Fm,mirror,parent h]

theorem occ_map (i : Fin 3) (X : Finset (Finset Blk ⊕ Blk)) :
    occ (X.image (Fm i)) = mirror i (occ X) := by
  rw [Fm, occ, left_map, right_map, union_map, occ, mirror, image_union]

theorem ok_map (L : ℕ) (i : Fin 3) (X : Finset (Finset Blk ⊕ Blk)) :
    Ok (Tch L) (X.image (Fm i)) ↔ Ok (Tch L) X := by
  rw [Fm, Ok, left_map, right_map, pw L, union_map, mirror, disjoint_image (inj i)]
  rfl

theorem units_map (h : Odd L) (i : Fin 3) (Λ Z : Finset Blk) :
    units (up (L := L)) (mirror i Λ) (mirror i Z) = mirror i (units (up (L := L)) Λ Z) := by
  unfold units mirror
  rw [filter_image]
  congr 1
  exact filter_congr fun x _ => by rw [parent h]; exact mem i _ _

variable {R : Type*} [CommRing R]

theorem wgt_map (h : Odd L) (i : Fin 3) (Λ : Finset Blk)
    (I : R → ℂ) (v : Blk → ℂ) (K : Finset Blk → R) (p : Blk → R) (X : Finset (Finset Blk ⊕ Blk)) :
    wgt (up (L := L)) (Tch L) (mirror i Λ) I v K p (X.image (Fm i)) =
    wgt (up (L := L)) (Tch L) Λ I (v ∘ reflectBlock i) (K ∘ mirror i) (p ∘ reflectBlock i) X := by
  unfold wgt
  simp only [ok_map L, supp_map _ _ (cl_map h i), units_map h, occ_map, sdiff, map_wt]
  rw [Fm, left_map, right_map, prod_image (injX i).injOn, prod_image (inj i).injOn]
  rfl

theorem fluct_map (h : Odd L) (i : Fin 3) (Λ : Finset Blk)
    (I : R → ℂ) (v : Blk → ℂ) (K : Finset Blk → R) (p : Blk → R) (Z : Finset Blk) :
    𝒮 (up (L := L)) (Tch L) (Tch L) (mirror i Λ) I v K p (mirror i Z) =
    𝒮 (up (L := L)) (Tch L) (Tch L) Λ I (v ∘ reflectBlock i) (K ∘ mirror i) (p ∘ reflectBlock i) Z := by
  unfold 𝒮
  rw [polys_map, map_disj (mirror i) (reflectBlock i) (polys Λ) Λ, ← Fm, act_map L _ (Fm i) (sum_inj (injX i) (inj i)) (cl_map h i)]
  simp_rw [wgt_map h]

def pull (i : Fin 3) (f : Finset Blk → Blk → ℂ) (W : Finset Blk) := f (mirror i W) ∘ reflectBlock i

theorem newW_map (i : Fin 3) (S : Finset (Finset Blk)) (w : Blk → ℂ) (f : Finset Blk → Blk → ℂ) :
    (newW w f (S.image (mirror i))) ∘ reflectBlock i = newW (w ∘ reflectBlock i) (pull i f) S := by
  funext l
  simp only [Function.comp_apply,newW,filter_image]
  have he : (S.filter fun W => reflectBlock i l ∈ mirror i W) = S.filter (fun W => l ∈ W) :=
    filter_congr fun W _ => mem i l W
  rw [he, prod_image (injX i).injOn]
  rfl

theorem Jp_map (L : ℕ) (i : Fin 3) (f : Finset Blk → Blk → ℂ)
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    Jp (Tch L) f (S.image (mirror i)) (mirror i Y) = Jp (Tch L) (pull i f) S Y := by
  unfold Jp
  rw [act_map L id _ (injX i) (fun _ => rfl)]
  simp only [prod_image (injX i).injOn, map_wt, pull]

theorem Kt_map (L : ℕ) (i : Fin 3) (w : Blk → ℂ) (K : Finset Blk → ℂ) (f : Finset Blk → Blk → ℂ)
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    Kt (Tch L) w K f (S.image (mirror i)) (mirror i Y) =
    Kt (Tch L) (w ∘ reflectBlock i) (K ∘ mirror i) (pull i f) S Y := by
  rw [Kt, Kt, Jp_map L, map_wt]
  rfl

theorem valid_map (L : ℕ) (i : Fin 3) (X : Finset (Finset Blk ⊕ Finset Blk)) :
    Valid (Tch L) (X.image (Em i)) ↔ Valid (Tch L) X := by
  simp only [Valid, Em, left_map, right_map, pw L, union_map, forall_mem_image, apart L]

theorem term_map (L : ℕ) (i : Fin 3) (S : Finset (Finset Blk)) (w : Blk → ℂ) (K : Finset Blk → ℂ)
    (f fi : Finset Blk → Blk → ℂ) (X : Finset (Finset Blk ⊕ Finset Blk)) :
    term (Tch L) w K f fi (S.image (mirror i)) (X.image (Em i)) =
    term (Tch L) (w ∘ reflectBlock i) (K ∘ mirror i) (pull i f) (pull i fi) S X := by
  have he (x : Finset Blk ⊕ Finset Blk) :
      Sum.elim id id (Em i x) = mirror i (Sum.elim id id x) := by cases x <;> rfl
  unfold term
  simp only [valid_map L, supp_map _ _ he]
  simp only [Em, left_map, right_map, union_map, sdiff, map_wt,
    newW_map, prod_image (injX i).injOn, Kt_map L]
  rfl

theorem extr_map (L : ℕ) (i : Fin 3) (Λ : Finset Blk) (S : Finset (Finset Blk))
    (w : Blk → ℂ) (K : Finset Blk → ℂ) (f fi : Finset Blk → Blk → ℂ) (Z : Finset Blk) :
    extr (Tch L) (mirror i Λ) w K f fi (S.image (mirror i)) (mirror i Z) =
    extr (Tch L) Λ (w ∘ reflectBlock i) (K ∘ mirror i) (pull i f) (pull i fi) S Z := by
  have he (x : Finset Blk ⊕ Finset Blk) :
      Sum.elim id id (Em i x) = mirror i (Sum.elim id id x) := by cases x <;> rfl
  unfold extr
  rw [polys_map, map_disj (mirror i) (mirror i), ← Em, act_map L _ (Em i) (sum_inj (injX i) (injX i)) he]
  simp_rw [term_map L]

end
end ConformalPhi4.BMS.Mirror
