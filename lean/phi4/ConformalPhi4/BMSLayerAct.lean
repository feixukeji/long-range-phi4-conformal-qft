import ConformalPhi4.BulkFlow
import ConformalPhi4.ConnStep

/-! 把第 0、1 层的候选和与第 i、i+1 层的候选和对应。 -/

open Finset
namespace ConformalPhi4.BMS.Layers
open Classical Flow Tiling Cluster Polymer Extraction

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem conn_map {r : α → α → Prop} {f : α → α} (hf : Function.Injective f)
    (hr : ∀ x y, r (f x) (f y) ↔ r x y) (S : Finset α) :
    Conn r (S.image f) ↔ Conn r S := by
  have back (hc : Conn r S) : Conn r (S.image f) := by
    have h := Step.conn_image (q := f) (fun x y => (hr x y).mpr) hc
    have hd : (fun x y : α => Classical.propDecidable (x=y)) = (inferInstance : DecidableEq α) :=
      Subsingleton.elim _ _
    rw [hd] at h
    exact h
  refine ⟨fun h => ⟨Finset.image_nonempty.mp h.1, ?_⟩, back⟩
  intro A ha hn hc
  apply image_injective hf
  apply h.2 _ (image_subset_image ha) (hn.image _)
  intro x hx y hy hn'
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact fun ht => hc a ha' b hb (fun h => hn' (mem_image_of_mem f h)) ((hr _ _).mp ht)

omit [DecidableEq α] [DecidableEq β] in
theorem sum_inj {f : α → α} {g : β → β} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Sum.map f g) := by
  rintro (x|x) (y|y) h <;> simp_all only [Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, hf.eq_iff, hg.eq_iff, reduceCtorEq]

theorem map_disj (f : α → α) (g : β → β) (A : Finset α) (B : Finset β) :
    (A.image f).disjSum (B.image g) = (A.disjSum B).image (Sum.map f g) := by
  ext x
  cases x <;> simp [mem_image, Sum.exists]

theorem left_map (f : α → α) (g : β → β) (S : Finset (α ⊕ β)) :
    (S.image (Sum.map f g)).toLeft = S.toLeft.image f := by
  ext a
  simp [mem_image, Sum.exists]

theorem right_map (f : α → α) (g : β → β) (S : Finset (α ⊕ β)) :
    (S.image (Sum.map f g)).toRight = S.toRight.image g := by
  ext b
  simp [mem_image, Sum.exists]

def liftB (i : ℕ) (x : Blk) : Blk := ⟨i + x.lev,x.pos⟩
noncomputable abbrev liftX (i : ℕ) := image (liftB i)

variable {L i : ℕ}

theorem inj (i : ℕ) : Function.Injective (liftB i) := by
  intro x y h
  exact Blk.ext (Nat.add_left_cancel (congrArg Blk.lev h)) (by have hh := congrArg Blk.pos h; exact hh)

theorem injX (i : ℕ) : Function.Injective (liftX i) := image_injective (inj i)

theorem touch (h : 0 < L) (i : ℕ) (x y : Blk) :
    Tch L (liftB i x) (liftB i y) ↔ Tch L x y := by
  have hp : (0:ℤ) < (L:ℤ)^i := by positivity
  refine forall_congr' fun j => ?_
  simp only [ctr, side, liftB, pow_add, mul_assoc]
  rw [← mul_sub, abs_mul, abs_of_pos hp, ← mul_add, mul_left_comm (2:ℤ)]
  exact mul_le_mul_iff_right₀ hp

theorem apart (h : 0 < L) (i : ℕ) (X Y : Finset Blk) :
    Apart (Tch L) (liftX i X) (liftX i Y) ↔ Apart (Tch L) X Y := by
  simp only [Apart, liftX, forall_mem_image, touch h]

theorem pw (h : 0 < L) (i : ℕ) (S : Finset (Finset Blk)) :
    PW (Apart (Tch L)) id (S.image (liftX i)) ↔ PW (Apart (Tch L)) id S := by
  simp only [PW, forall_mem_image, ne_eq, (injX i).eq_iff, id_eq, apart h]

theorem union_map (i : ℕ) (S : Finset (Finset Blk)) :
    U (S.image (liftX i)) = liftX i (U S) := by
  rw [U, image_biUnion, U, liftX, biUnion_image]
  rfl

theorem supp_map (s : α → Finset Blk) (f : α → α) (hs : ∀ x, s (f x) = liftX i (s x))
    (S : Finset α) : supp s (S.image f) = liftX i (supp s S) := by
  simp only [supp, image_biUnion, hs, liftX, biUnion_image]

theorem act_map {R : Type*} [CommRing R] (h : 0 < L)
    (s : α → Finset Blk) (f : α → α) (hf : Function.Injective f)
    (hs : ∀ x, s (f x) = liftX i (s x)) (S : Finset α) (Φ : Finset α → R) (Z : Finset Blk) :
    Extraction.act (Tch L) s (S.image f) Φ (liftX i Z) =
      Extraction.act (Tch L) s S (fun X => Φ (X.image f)) Z := by
  have hr (x y : α) : tch (Tch L) s (f x) (f y) ↔ tch (Tch L) s x y := by
    rw [tch, tch, hs, hs, apart h, hf.eq_iff]
  have hc (A : Finset α) : Conn (tch (Tch L) s) (A.image f) ↔ Conn (tch (Tch L) s) A :=
    conn_map hf hr A
  unfold Extraction.act
  rw [powerset_image, filter_image, filter_image, sum_image (image_injective hf).injOn]
  apply sum_congr _ (fun _ _ => rfl)
  ext A
  simp only [mem_filter, hc, supp_map s f hs, (injX i).eq_iff]

theorem polys_map (i : ℕ) (X : Finset Blk) :
    polys (liftX i X) = (polys X).image (liftX i) := by
  unfold polys liftX
  rw [powerset_image,filter_image]
  congr 1
  exact filter_congr fun _ _ => image_nonempty

theorem smA_map (h : 0 < L) (i : ℕ) (X : Finset Blk) :
    SmA L (liftX i X) = (SmA L X).image (liftX i) := by
  unfold SmA liftX
  rw [powerset_image,filter_image]
  congr 1
  exact filter_congr fun Y _ => and_congr (conn_map (inj i) (touch h i) Y)
    (by rw [card_image_of_injective _ (inj i)])

theorem nb_map (i : ℕ) (X : Finset Blk) : nb (liftX i X) = liftX i (nb X) := by
  unfold nb liftX
  rw [image_biUnion, biUnion_image]
  apply biUnion_congr rfl
  intro x _
  rw [image_image]
  rfl

theorem kids_map (i : ℕ) (X : Finset Blk) (hl : ∀ x ∈ X, x.lev = 1) :
    kids L (liftX i X) = liftX i (kids L X) := by
  unfold kids liftX
  rw [image_biUnion, biUnion_image]
  apply biUnion_congr rfl
  intro x hx
  rw [image_image]
  apply image_congr
  intro y _
  exact Blk.ext (by simp [liftB, hl x hx]) rfl

theorem sm_map (h : 0 < L) (i : ℕ) (l : Blk) :
    sm L (liftB i l) = (sm L l).image (liftX i) := by
  unfold sm
  rw [← image_singleton (f := liftB i), nb_map, smA_map h, filter_image]
  congr 1
  apply filter_congr
  intro X _
  simp [liftX, mem_image, (inj i).eq_iff]

end ConformalPhi4.BMS.Layers
