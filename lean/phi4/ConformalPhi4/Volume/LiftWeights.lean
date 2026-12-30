import ConformalPhi4.Volume.Small

/-! Matching the uncovered, extracted, and vacuum weights on the patch. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Tiling Cluster BMS Extraction Classical


variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)} {f : Site a → Grid}

omit [NeZero a] in
lemma residue_upper (he : ∀ x, reduce a (f x) = x) (x) :
    residue a (upper f x) = x := he x

lemma residue_lower (he : ∀ x, reduce a (f x) = x) (x : Site (a*L)) :
    residue (a*L) (lower L f x) = x := by
  have hl : Lift {parent a L x} f := by
    refine ⟨fun i _ => he i,?_⟩
    intro i hi j hj _
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact ConformalPhi4.Lattice.touch_refl _
  exact child_section hl (mem_child_chart.mpr (mem_singleton_self _))

omit [NeZero a] in
lemma project_section {p : Site a → Blk} (h : ∀ x, residue a (p x) = x) (X : Finset (Site a)) :
    project a (X.image p) = X := by
  rw [project,image_image]
  exact (image_congr (g := id) (fun x _ => h x)).trans image_id

local instance (priority := high) weightEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

lemma children_fibre (h : Lift X f) (he : ∀ x, reduce a (f x) = x) (ho : Odd L)
    {i : Site a} (hi : i ∈ X) :
    ((univ : Finset (Site (a*L))).filter (fun x => parent a L x = i)).image (lower L f) =
      (kids L (nb (X.image (upper f)))).filter (fun z => up (L := L) z = upper f i) := by
  have hi' := mem_image_of_mem (upper f) hi
  have hk : (children L X).image (lower L f) = kids L (X.image (upper f)) := children_kids ho h
  ext z
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hu := (up_lower f x).trans (congrArg (upper f) hx)
    exact ⟨(mem_kids ho (nb_lev (upper_level f X))).mpr (hu.symm ▸ self_nb _ hi'),hu⟩
  rintro ⟨_,hz⟩
  have hz' : z ∈ (children L X).image (lower L f) := by
    rw [hk,mem_kids ho (upper_level _ _),hz]
    exact hi'
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz'
  exact ⟨x,upper_inj he ((up_lower f x).symm.trans hz),rfl⟩

namespace Slice
variable (s : Slice a L)

def blockV (z : Blk) := s.v (residue (a*L) z)
def blockF (W : Finset Blk) (z : Blk) :=
  s.F₀ (project a W) (residue a z) + s.F₁ (project a W) (residue a z)
def blockE (z : Blk) := ∑ W ∈ sm L z, s.F₀ (project a W) (residue a z)
def whole (L : ℕ) (Z : Finset Blk) := kids L (nb Z)
def blockGrouped (Z : Finset Blk) := blockedWeight L (whole L Z) s.blockV
def blockNew (Z : Finset Blk) :=
  newW (s.blockGrouped Z) (fun W z => Complex.exp (s.blockF W z)) (SmA L (nb Z))

variable (h : Lift X f) (he : ∀ x, reduce a (f x) = x) (ho : Odd L) (ha : 29 ≤ a)
include h he ho

theorem blockGrouped_eq {i : Site a} (hi : i ∈ X) :
    s.blockGrouped (X.image (upper f)) (upper f i) = s.grouped i := by
  unfold blockGrouped blockedWeight whole Extraction.wt grouped
  rw [← children_fibre h he ho hi,prod_image (lower_inj (L := L) he).injOn]
  exact prod_congr rfl fun x _ => congrArg s.v (residue_lower he x)

include ha

theorem blockNew_eq {i : Site a} (hi : i ∈ X) :
    s.blockNew (X.image (upper f)) (upper f i) = newW s.grouped s.factor (small a) i := by
  rw [blockNew,newW,newW,s.blockGrouped_eq h he ho hi,
    filter_small ho.pos (upper_level _ _) (mem_image_of_mem _ hi)]
  refine congrArg (s.grouped i * ·) ?_
  have hh := small_prod ha ho.pos (upper f i) (fun W => s.factor W i)
  rw [residue_upper he] at hh
  simp only [blockF,residue_upper he]
  unfold factor at *
  convert hh using 1
  congr!

omit h [NeZero L] in
theorem blockE_eq (i : Site a) : Complex.exp (s.blockE (upper f i)) = s.vac i := by
  rw [blockE,Complex.exp_sum,vac]
  have hh := small_prod ha ho.pos (upper f i) (fun W => Complex.exp (s.F₀ W i))
  rw [residue_upper he] at hh
  simp only [residue_upper he]
  convert hh using 1
  congr!

omit h ho ha [NeZero L] [NeZero a] in
theorem blockF_eq (W : Finset (Site a)) (i : Site a) :
    Complex.exp (s.blockF (W.image (upper f)) (upper f i)) = s.factor W i := by
  rw [blockF,project_section (residue_upper he),residue_upper he]; rfl

end Slice
end
end ConformalPhi4.Volume
