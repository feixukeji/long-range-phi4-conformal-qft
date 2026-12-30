import ConformalPhi4.BMSLayerAct

/-! B9 与 B10 的逐层重标记。积分与函数输入暂时保持一般形式。 -/

open Finset
namespace ConformalPhi4.BMS.Layers
open Classical Flow Tiling Cluster Polymer Extraction Reblock Step
noncomputable section

variable {L i : ℕ}

theorem mem_lift (i : ℕ) (x : Blk) (X : Finset Blk) :
    liftB i x ∈ liftX i X ↔ x ∈ X := by simp [liftX, mem_image, (inj i).eq_iff]

theorem sdiff (i : ℕ) (X Y : Finset Blk) : liftX i X \ liftX i Y = liftX i (X \ Y) :=
  (image_sdiff _ _ (inj i)).symm

theorem map_wt (i : ℕ) (v : Blk → ℝ) (X : Finset Blk) :
    wt v (liftX i X) = wt (v ∘ liftB i) X := prod_image (inj i).injOn

theorem map_up (i : ℕ) (X : Finset Blk) :
    (liftX i X).image (up (L := L)) = liftX i (X.image (up (L := L))) := by
  unfold liftX
  rw [image_image, image_image]
  rfl

theorem map_vL (i : ℕ) (Λ : Finset Blk) (v : Blk → ℝ) :
    (vL (up (L := L)) (liftX i Λ) v) ∘ liftB i =
    vL (up (L := L)) Λ (v ∘ liftB i) := by
  funext l
  unfold vL
  rw [Function.comp_apply, liftX, filter_image, map_wt]
  congr 1
  exact filter_congr fun x _ => (show liftB i (up (L := L) x) = liftB i l ↔ up (L := L) x = l from (inj i).eq_iff)

def Fm (i : ℕ) := Sum.map (liftX i) (liftB i)
def Em (i : ℕ) := Sum.map (liftX i) (liftX i)

theorem cl_map (i : ℕ) (a : Finset Blk ⊕ Blk) :
    cl (up (L := L)) (Fm i a) = liftX i (cl (up (L := L)) a) := by
  cases a with
  | inl X => exact map_up _ _
  | inr x => exact (image_singleton (f := liftB i) (a := up (L := L) x)).symm

theorem occ_map (i : ℕ) (X : Finset (Finset Blk ⊕ Blk)) :
    occ (X.image (Fm i)) = liftX i (occ X) := by
  rw [Fm, occ, left_map, right_map, union_map, occ, liftX, image_union]

theorem ok_map (h : 0 < L) (i : ℕ) (X : Finset (Finset Blk ⊕ Blk)) :
    Ok (Tch L) (X.image (Fm i)) ↔ Ok (Tch L) X := by
  rw [Fm, Ok, left_map, right_map, pw h, union_map, liftX, disjoint_image (inj i)]
  rfl

theorem units_map (i : ℕ) (Λ Z : Finset Blk) :
    units (up (L := L)) (liftX i Λ) (liftX i Z) = liftX i (units (up (L := L)) Λ Z) := by
  unfold units liftX
  rw [filter_image]
  congr 1
  exact filter_congr fun x _ => mem_lift i (up (L := L) x) Z

variable {R : Type*} [CommRing R]

theorem wgt_map (h : 0 < L) (i : ℕ) (Λ : Finset Blk)
    (I : R → ℝ) (v : Blk → ℝ) (K : Finset Blk → R) (p : Blk → R) (X : Finset (Finset Blk ⊕ Blk)) :
    wgt (up (L := L)) (Tch L) (liftX i Λ) I v K p (X.image (Fm i)) =
    wgt (up (L := L)) (Tch L) Λ I (v ∘ liftB i) (K ∘ liftX i) (p ∘ liftB i) X := by
  unfold wgt
  simp only [ok_map h, supp_map _ _ (cl_map i), units_map, occ_map, sdiff, map_wt]
  rw [Fm, left_map, right_map, prod_image (injX i).injOn, prod_image (inj i).injOn]
  rfl

theorem fluct_map (h : 0 < L) (i : ℕ) (Λ : Finset Blk)
    (I : R → ℝ) (v : Blk → ℝ) (K : Finset Blk → R) (p : Blk → R) (Z : Finset Blk) :
    𝒮 (up (L := L)) (Tch L) (Tch L) (liftX i Λ) I v K p (liftX i Z) =
    𝒮 (up (L := L)) (Tch L) (Tch L) Λ I (v ∘ liftB i) (K ∘ liftX i) (p ∘ liftB i) Z := by
  unfold 𝒮
  rw [polys_map, map_disj (liftX i) (liftB i) (polys Λ) Λ, ← Fm, act_map h _ (Fm i) (sum_inj (injX i) (inj i)) (cl_map i)]
  simp_rw [wgt_map h]

def pull (i : ℕ) (f : Finset Blk → Blk → ℝ) (W : Finset Blk) := f (liftX i W) ∘ liftB i

theorem newW_map (i : ℕ) (S : Finset (Finset Blk)) (w : Blk → ℝ) (f : Finset Blk → Blk → ℝ) :
    (newW w f (S.image (liftX i))) ∘ liftB i = newW (w ∘ liftB i) (pull i f) S := by
  funext l
  simp only [Function.comp_apply,newW,filter_image]
  have he : (S.filter fun W => liftB i l ∈ liftX i W) = S.filter (fun W => l ∈ W) :=
    filter_congr fun W _ => mem_lift i l W
  rw [he, prod_image (injX i).injOn]
  rfl

theorem Jp_map (h : 0 < L) (i : ℕ) (f : Finset Blk → Blk → ℝ)
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    Jp (Tch L) f (S.image (liftX i)) (liftX i Y) = Jp (Tch L) (pull i f) S Y := by
  unfold Jp
  rw [act_map h id _ (injX i) (fun _ => rfl)]
  simp only [prod_image (injX i).injOn, map_wt, pull]

theorem Kt_map (h : 0 < L) (i : ℕ) (w : Blk → ℝ) (K : Finset Blk → ℝ) (f : Finset Blk → Blk → ℝ)
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    Kt (Tch L) w K f (S.image (liftX i)) (liftX i Y) =
    Kt (Tch L) (w ∘ liftB i) (K ∘ liftX i) (pull i f) S Y := by
  rw [Kt, Kt, Jp_map h, map_wt]
  rfl

theorem valid_map (h : 0 < L) (i : ℕ) (X : Finset (Finset Blk ⊕ Finset Blk)) :
    Valid (Tch L) (X.image (Em i)) ↔ Valid (Tch L) X := by
  simp only [Valid, Em, left_map, right_map, pw h, union_map, forall_mem_image, apart h]

theorem term_map (h : 0 < L) (i : ℕ) (S : Finset (Finset Blk)) (w : Blk → ℝ) (K : Finset Blk → ℝ)
    (f fi : Finset Blk → Blk → ℝ) (X : Finset (Finset Blk ⊕ Finset Blk)) :
    term (Tch L) w K f fi (S.image (liftX i)) (X.image (Em i)) =
    term (Tch L) (w ∘ liftB i) (K ∘ liftX i) (pull i f) (pull i fi) S X := by
  have he (x : Finset Blk ⊕ Finset Blk) :
      Sum.elim id id (Em i x) = liftX i (Sum.elim id id x) := by cases x <;> rfl
  unfold term
  simp only [valid_map h, supp_map _ _ he]
  simp only [Em, left_map, right_map, union_map, sdiff, map_wt,
    newW_map, prod_image (injX i).injOn, Kt_map h]
  rfl

theorem extr_map (h : 0 < L) (i : ℕ) (Λ : Finset Blk) (S : Finset (Finset Blk))
    (w : Blk → ℝ) (K : Finset Blk → ℝ) (f fi : Finset Blk → Blk → ℝ) (Z : Finset Blk) :
    extr (Tch L) (liftX i Λ) w K f fi (S.image (liftX i)) (liftX i Z) =
    extr (Tch L) Λ (w ∘ liftB i) (K ∘ liftX i) (pull i f) (pull i fi) S Z := by
  have he (x : Finset Blk ⊕ Finset Blk) :
      Sum.elim id id (Em i x) = liftX i (Sum.elim id id x) := by cases x <;> rfl
  unfold extr
  rw [polys_map, map_disj (liftX i) (liftX i), ← Em, act_map h _ (Em i) (sum_inj (injX i) (injX i)) he]
  simp_rw [term_map h]

theorem step_map (h : 0 < L) (i : ℕ) (Λ : Finset Blk) (S : Finset (Finset Blk))
    (I : R → ℝ) (v : Blk → ℝ) (K : Finset Blk → R) (p : Blk → R)
    (f fi : Finset Blk → Blk → ℝ) (Z : Finset Blk) :
    K₂ (Tch L) (up (L := L)) (liftX i Λ) (S.image (liftX i)) I v K p f fi (liftX i Z) =
    K₂ (Tch L) (up (L := L)) Λ S I (v ∘ liftB i) (K ∘ liftX i) (p ∘ liftB i)
      (pull i f) (pull i fi) Z := by
  unfold K₂
  rw [map_up, extr_map h, map_vL]
  congr 1
  funext Y
  exact fluct_map h i Λ I v K p Y

end
end ConformalPhi4.BMS.Layers
