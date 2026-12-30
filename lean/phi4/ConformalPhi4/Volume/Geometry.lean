import ConformalPhi4.Volume.Torus

/-! The size gain of reblocking holds on the quotient itself. An open walk
can always be lifted even when a consistent lift of its support is impossible. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Tiling Cluster ConformalPhi4.Lattice Classical

variable {a L : ℕ} [NeZero a]

theorem degree (Λ : Finset (Site a)) (x : Site a) :
    (Λ.filter (Adj x)).card ≤ 27 := by
  have hs : Λ.filter (Adj x) ⊆ (box (rep x) 1).image (reduce a) := by
    intro y hy
    have ht := (mem_filter.mp hy).2
    obtain ⟨u,hu,h⟩ := edge_lift (x := rep x) (y := y) (by rwa [reduce_rep])
    exact mem_image.mpr ⟨u,mem_box.mpr (fun i => touch_symm h i),hu⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_box]; norm_num))

theorem lift_walk (l : List (Site a)) (hl : l.IsChain Adj) :
    ∃ u : List Grid, u.IsChain Touch ∧ u.map (reduce a) = l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨u,hu,he⟩ := ih hl.tail
    subst l
    cases u with
    | nil => exact ⟨[rep x],by simp⟩
    | cons b u =>
      obtain ⟨z,hz,ht⟩ := edge_lift (x := b) (y := x)
        (adj_symm (List.isChain_cons_cons.mp hl).1)
      exact ⟨z::b::u,List.IsChain.cons_cons (touch_symm ht) hu,by simp [hz]⟩

variable [NeZero L]

section
local instance (priority := high) gridEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
lemma walk_parents (l : List (Site (a*L))) (hl : l.IsChain Adj) (hlen : l.length ≤ L) :
    (l.map (parent a L)).toFinset.card ≤ 8 := by
  obtain ⟨u,hu,rfl⟩ := lift_walk l hl
  rw [List.length_map] at hlen
  have h₁ : ((u.map (reduce (a*L))).map (parent a L)).toFinset =
      (u.map (par L)).toFinset.image (reduce a) := by
    ext y
    simp only [List.mem_toFinset,List.mem_map,mem_image]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(parent_reduce x).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,parent_reduce x⟩
  rw [h₁]
  refine card_image_le.trans (card_le_eight ?_)
  intro x hx y hy i
  simp only [List.mem_toFinset,List.mem_map] at hx hy
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  have hp : 0 < (L:ℤ) := by exact_mod_cast NeZero.pos L
  exact par_near hp ((chain_near u hu x hx y hy i).trans (by omega))

/-- Dilation gain including winding polymers. -/
theorem parent_shrink (hL : 180 ≤ L) {X : Finset (Site (a*L))} (hc : Conn Adj X)
    (hX : 9 ≤ X.card) : 9 * (X.image (parent a L)).card ≤ 8 * X.card := by
  have h := Walk.card_image_le (T := Adj) (fun _ _ => adj_symm) (parent a L)
    (NeZero.pos L) walk_parents hc
  have hh : (X.image (parent a L)).card ≤ 8 * ((2 * X.card - 1) / L + 1) := by
    refine le_trans ?_ h
    exact le_of_eq (by congr!)
  have hd : (2*X.card-1)/L ≤ (2*X.card-1)/180 := Nat.div_le_div_left hL (by norm_num)
  omega

end

def children (L : ℕ) [NeZero L] (X : Finset (Site a)) :=
  univ.filter fun x => parent a L x ∈ X

def childLift (L : ℕ) (f : Site a → Grid) (x : Site (a*L)) : Grid :=
  fun i => rep x i + (f (parent a L x) i - par L (rep x) i) * L

omit [NeZero a] in
lemma par_childLift (f : Site a → Grid) (x : Site (a*L)) :
    par L (childLift L f x) = f (parent a L x) := by
  have hl : (L:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  funext i
  unfold childLift par
  rw [add_right_comm,Int.add_mul_ediv_right _ _ hl,add_sub_cancel]

variable {X : Finset (Site a)} {f : Site a → Grid}

lemma child_section (h : Lift X f) {x : Site (a*L)} (hx : x ∈ children L X) :
    reduce (a*L) (childLift L f x) = x := by
  have he := h.sectionOn _ (mem_filter.mp hx).2
  apply Eq.trans _ (reduce_rep x)
  funext i
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [Nat.cast_mul]
  have hh : f (parent a L x) i ≡ par L (rep x) i [ZMOD (a:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ a).mp (congrFun he i)
  exact (show rep x i + (f (parent a L x) i - par L (rep x) i) * L ≡ rep x i
    [ZMOD (a:ℤ)*L] by
      simpa using ((hh.sub_right (par L (rep x) i)).mul_right' (c := (L:ℤ))).add_left (rep x i))

def Narrow (X : Finset (Site a)) (f : Site a → Grid) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ i, |f x i - f y i| ≤ (a:ℤ)-2

lemma child_narrow (ho : Odd L) (hb : Narrow X f) :
    Narrow (children L X) (childLift L f) := by
  intro x hx y hy i
  have hp (z : Site (a*L)) : 2 * |childLift L f z i - L * f (parent a L z) i| ≤ (L:ℤ)-1 := by
    rw [← par_childLift (L := L) f z]
    exact par_bound ho _
  have hm := mul_le_mul_of_nonneg_left (hb _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 i)
    (Nat.cast_nonneg L : (0:ℤ) ≤ L)
  rw [← abs_of_nonneg (Nat.cast_nonneg L : (0:ℤ) ≤ L),← abs_mul,abs_of_nonneg (Nat.cast_nonneg L : (0:ℤ) ≤ L)] at hm
  have hf (z : Site (a*L)) := (abs_le.mp (show |childLift L f z i - L * f (parent a L z) i| ≤
      ((L:ℤ)-1)/2 by have := hp z; omega))
  rw [Nat.cast_mul,abs_le]
  have ht := abs_le.mp hm
  have hl : 0 < (L:ℤ) := by exact_mod_cast ho.pos
  constructor <;> linarith [hf x,hf y,Int.ediv_mul_le ((L:ℤ)-1) (by norm_num : (2:ℤ) ≠ 0)]

omit [NeZero a] in
lemma lift_of_narrow (hs : ∀ x ∈ X, reduce a (f x) = x) (hb : Narrow X f) : Lift X f := by
  refine ⟨hs,fun x hx y hy ht i => ?_⟩
  obtain ⟨t,ht,he⟩ := ht i
  have hc : ((f x i - f y i : ℤ) : ZMod a) = (t : ZMod a) := by
    rw [Int.cast_sub,he]
    exact congrArg₂ (· - ·) (congrFun (hs x hx) i) (congrFun (hs y hy) i)
  rwa [eq_of_close hc (by
    have := abs_le.mp (hb _ hx _ hy i); have := abs_le.mp ht; rw [abs_lt]; omega)]

theorem lift_children (ho : Odd L) (h : Lift X f) (hb : Narrow X f) :
    Lift (children L X) (childLift L f) ∧ Narrow (children L X) (childLift L f) :=
  ⟨lift_of_narrow (fun _ hx => child_section h hx) (child_narrow ho hb),child_narrow ho hb⟩

omit [NeZero L] in
lemma eq_of_parent (ho : Odd L) {u v : Grid}
    (he : reduce (a*L) u = reduce (a*L) v) (hp : par L u = par L v) : u = v := by
  funext i
  have h₁ : 2*|u i - (L:ℤ)*par L u i| ≤ L-1 := par_bound ho _
  have h₂ : 2*|v i - (L:ℤ)*par L v i| ≤ L-1 := par_bound ho _
  rw [hp] at h₁
  have hn : L ≤ a*L := Nat.le_mul_of_pos_left _ (NeZero.pos a)
  apply eq_of_close (a := a*L) (congrFun he i)
  have ht := abs_sub_le (u i) ((L:ℤ)*par L v i) (v i)
  rw [abs_sub_comm ((L:ℤ)*par L v i) (v i)] at ht
  omega

theorem children_kids (ho : Odd L) (h : Lift X f) :
    (children L X).image (block 0 ∘ childLift L f) = kids L (X.image (block 1 ∘ f)) := by
  have hA : ∀ z ∈ X.image (block 1 ∘ f), z.lev = 0+1 := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    rfl
  ext z
  rw [mem_kids ho hA]
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨parent a L x,(mem_filter.mp hx).2,
      Blk.ext rfl (par_childLift f x).symm⟩
  intro hz
  obtain ⟨u,hu,he⟩ := mem_image.mp hz
  have hp : f u = par L z.pos := congrArg Blk.pos he
  have hl : 1 = z.lev + 1 := congrArg Blk.lev he
  let x := reduce (a*L) z.pos
  have hx : parent a L x = u := by
    unfold x
    rw [parent_reduce,← hp,h.sectionOn u hu]
  have hcx : x ∈ children L X := mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hu⟩
  refine mem_image.mpr ⟨x,hcx,Blk.ext (show 0 = z.lev by omega) ?_⟩
  exact eq_of_parent ho (child_section h hcx) (by change par L (childLift L f x) = _; rw [par_childLift,hx,hp])

end
end ConformalPhi4.Volume
