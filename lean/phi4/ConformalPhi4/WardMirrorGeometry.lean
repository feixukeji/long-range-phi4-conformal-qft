import ConformalPhi4.WardLocalCorner

/-! Coordinate reflection on the centered odd blocking. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}

abbrev mirror (i : Fin 3) := image (reflectBlock i)

theorem inj (i : Fin 3) : Function.Injective (reflectBlock i) := (blockReflection i).injective
theorem injX (i : Fin 3) : Function.Injective (mirror i) := image_injective (inj i)
@[simp] theorem twice (i : Fin 3) (x : Blk) : reflectBlock i (reflectBlock i x) = x :=
  (blockReflection i).left_inv x
@[simp] theorem mem (i : Fin 3) (x : Blk) (X : Finset Blk) :
    reflectBlock i x ∈ mirror i X ↔ x ∈ X := by simp [mirror,mem_image,(inj i).eq_iff]

theorem touch (L : ℕ) (i : Fin 3) (x y : Blk) :
    Tch L (reflectBlock i x) (reflectBlock i y) ↔ Tch L x y := by
  refine forall_congr' fun j => ?_
  by_cases h : j = i
  · simp only [Tiling.ctr,side,reflectBlock,if_pos h,mul_neg,neg_sub_neg,abs_sub_comm]
  · simp only [Tiling.ctr,side,reflectBlock,if_neg h]

theorem poly (i : Fin 3) {j : ℕ} :
    IsPoly L j (mirror i X) ↔ IsPoly L j X := by
  rw [IsPoly,IsPoly,Layers.conn_map (inj i) (touch L i)]
  simp [mirror,reflectBlock]

lemma par_neg (ho : Odd L) (n : ℤ) :
    (-n+(L:ℤ)/2)/L = -((n+(L:ℤ)/2)/L) := by
  let a := (-n+(L:ℤ)/2)/L
  let b := (n+(L:ℤ)/2)/L
  have h₁ : 2*|-n - (L:ℤ)*a| ≤ L-1 := par_bound ho (-n)
  have h₂ : 2*|n - (L:ℤ)*b| ≤ L-1 := par_bound ho n
  have hl : (0:ℤ) < L := by exact_mod_cast ho.pos
  have hh : - (L:ℤ) < (L:ℤ)*(a+b) ∧ (L:ℤ)*(a+b) < L := by
    constructor <;> linarith [neg_le_abs (-n - (L:ℤ)*a),le_abs_self (-n - (L:ℤ)*a),
      neg_le_abs (n - (L:ℤ)*b),le_abs_self (n - (L:ℤ)*b)]
  change a = -b
  have ha : (-1:ℤ) < a+b := (mul_lt_mul_iff_right₀ hl).mp (by simpa using hh.1)
  have hb : a+b < (1:ℤ) := (mul_lt_mul_iff_right₀ hl).mp (by simpa using hh.2)
  omega

theorem parent (ho : Odd L) (i : Fin 3) (x : Blk) :
    up (L := L) (reflectBlock i x) = reflectBlock i (up (L := L) x) := by
  refine Blk.ext rfl ?_
  funext j
  by_cases hj : j = i
  · simp only [up,reflectBlock,Lattice.par,if_pos hj,par_neg ho]
  · simp only [up,reflectBlock,Lattice.par,if_neg hj]

theorem map_up (ho : Odd L) (i : Fin 3) (X : Finset Blk) :
    (mirror i X).image (up (L := L)) = mirror i (X.image (up (L := L))) := by
  simp only [mirror,image_image,Function.comp_def,parent ho]

lemma pos_diff (i : Fin 3) (x y : Blk) (j : Fin 3) :
    |(reflectBlock i x).pos j - (reflectBlock i y).pos j| = |x.pos j-y.pos j| := by
  by_cases h : j = i
  · simp only [reflectBlock,if_pos h,neg_sub_neg,abs_sub_comm]
  · simp [reflectBlock,h]

lemma image_eq (i : Fin 3) (h : ∀ l, reflectBlock i l ∈ Y ↔ l ∈ X) : Y = mirror i X := by
  ext x
  have hx := h (reflectBlock i x)
  rw [twice] at hx
  rw [hx]
  exact ⟨fun hm => by simpa using mem_image_of_mem (reflectBlock i) hm,fun hm => by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hm; rwa [twice]⟩

lemma in_nb (l : Blk) : l ∈ nb X ↔ ∃ x ∈ X, l.lev = x.lev ∧ l.pos ∈ box x.pos 14 := by
  rw [nb,mem_biUnion]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨x,hx,rfl,ha⟩
  · rintro ⟨x,hx,he,hp⟩
    exact ⟨x,hx,mem_image.mpr ⟨l.pos,hp,Blk.ext he.symm rfl⟩⟩

theorem nb_map (i : Fin 3) (X : Finset Blk) : nb (mirror i X) = mirror i (nb X) := by
  apply image_eq
  intro l
  simp only [in_nb,mirror,exists_mem_image,mem_box,pos_diff]
  rfl

lemma in_kids (L : ℕ) (l : Blk) :
    l ∈ kids L X ↔ ∃ x ∈ X, l.lev = x.lev-1 ∧
      (∀ j, |l.pos j - (L:ℤ)*x.pos j| ≤ L) ∧ (up (L := L) l).pos = x.pos := by
  rw [kids,mem_biUnion]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨x,hx,rfl,mem_box.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  · rintro ⟨x,hx,he,hp,hq⟩
    exact ⟨x,hx,mem_image.mpr ⟨l.pos,mem_filter.mpr ⟨mem_box.mpr hp,hq⟩,Blk.ext he.symm rfl⟩⟩

theorem kids_map (ho : Odd L) (i : Fin 3) (X : Finset Blk) :
    kids L (mirror i X) = mirror i (kids L X) := by
  apply image_eq
  intro l
  simp only [in_kids,mirror,exists_mem_image,parent ho]
  refine exists_congr fun x => and_congr_right fun _ => and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun j => ?_
    by_cases h : j = i
    · simp only [reflectBlock,if_pos h,mul_neg,neg_sub_neg,abs_sub_comm]
    · simp [reflectBlock,h]
  · simp only [funext_iff,reflectBlock]
    exact forall_congr' fun j => by split <;> simp

theorem clos_map (ho : Odd L) (i : Fin 3) (X : Finset Blk) :
    FSp.clos L (mirror i X) = (FSp.clos L X).image (mirror i) := by
  rw [FSp.clos,FSp.clos,kids_map ho,mirror,powerset_image,filter_image]
  congr 1
  refine filter_congr fun Y _ => ?_
  rw [poly,card_image_of_injective _ (inj i),map_up ho,(injX i).eq_iff]

end
end ConformalPhi4.BMS.Mirror
