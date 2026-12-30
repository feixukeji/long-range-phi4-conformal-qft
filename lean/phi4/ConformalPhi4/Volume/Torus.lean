import ConformalPhi4.Num156
import Mathlib.Data.ZMod.Basic

/-! Cubic quotient lattice in block units. Contact includes edges and vertices.
A cut through an unused residue in each coordinate gives a simultaneous lift
of all edges, even for polymers crossing the chosen fundamental cell. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open ConformalPhi4.Lattice Tiling Cluster Classical

abbrev Grid := Fin 3 → ℤ
abbrev Site (a : ℕ) := Fin 3 → ZMod a
def period (L M q : ℕ) := (q + 3) * L ^ M

theorem period_succ (L M q : ℕ) : period L (M+1) q = period L M q * L := by
  rw [period,period,pow_succ,mul_assoc]

theorem period_ge {L : ℕ} (hL : 1 ≤ L) (M q : ℕ) : q + 3 ≤ period L M q :=
  Nat.le_mul_of_pos_right _ (pow_pos hL _)

def reduce (a : ℕ) (x : Grid) : Site a := fun i => x i
def rep {a : ℕ} (x : Site a) : Grid := fun i => (x i).val

variable {a L : ℕ}

@[simp] theorem reduce_rep [NeZero a] (x : Site a) : reduce a (rep x) = x := by
  funext i
  simp [reduce,rep]

def Adj (x y : Site a) : Prop := ∀ i, ∃ t : ℤ, |t| ≤ 1 ∧ (t : ZMod a) = x i - y i

lemma adj_refl (x : Site a) : Adj x x := fun _ => ⟨0,by simp,by simp⟩

lemma adj_symm {x y : Site a} (h : Adj x y) : Adj y x := by
  intro i
  obtain ⟨t,ht,he⟩ := h i
  exact ⟨-t,by simpa using ht,by rw [Int.cast_neg,he,neg_sub]⟩

lemma adj_reduce {x y : Grid} (h : Touch x y) : Adj (reduce a x) (reduce a y) :=
  fun i => ⟨x i - y i,h i,Int.cast_sub _ _⟩

lemma eq_of_close {r s : ℤ} (he : (r : ZMod a) = (s : ZMod a)) (hb : |r-s| < a) : r = s := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.symm
  by_contra hn
  have := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) ((dvd_abs _ _).mpr hd)
  exact (not_lt_of_ge this) hb

/-- Every torus edge lifts from any given lift of its initial vertex. -/
theorem edge_lift {x : Grid} {y : Site a} (h : Adj (reduce a x) y) :
    ∃ z : Grid, reduce a z = y ∧ Touch x z := by
  choose t ht he using h
  refine ⟨fun i => x i - t i,?_,fun i => by simpa using ht i⟩
  funext i
  change ((x i - t i : ℤ) : ZMod a) = _
  rw [Int.cast_sub,he,reduce,sub_sub_cancel]

/-- Division by L is taken with the block centred at zero. -/
def parent (a L : ℕ) (x : Site (a * L)) : Site a := reduce a (par L (rep x))

lemma par_congr (hL : 0 < L) {x y : Grid} (h : reduce (a * L) x = reduce (a * L) y) :
    reduce a (par L x) = reduce a (par L y) := by
  funext i
  have hxy := (ZMod.intCast_eq_intCast_iff (x i) (y i) (a * L)).mp (congrFun h i)
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp hxy
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨t,?_⟩
  unfold par
  rw [ht,Nat.cast_mul,show x i + ↑a * ↑L * t + ↑L/2 =
    (x i + (L:ℤ)/2) + (↑a*t)*↑L by ring,Int.add_mul_ediv_right _ _ (by omega : (L:ℤ) ≠ 0)]

@[simp] theorem parent_reduce [NeZero a] [NeZero L] (x : Grid) :
    parent a L (reduce (a * L) x) = reduce a (par L x) :=
  par_congr (NeZero.pos L) (reduce_rep _)

theorem parent_adj [NeZero a] (hL : 1 < L) {x y : Site (a*L)} (h : Adj x y) :
    Adj (parent a L x) (parent a L y) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨z,hz,ht⟩ := edge_lift (x := rep x) (y := y) (by rwa [reduce_rep])
  rw [← hz,parent_reduce]
  exact adj_reduce (par_touch (by exact_mod_cast hL : 1 < (L:ℤ)) ht)

theorem parent_surjective [NeZero a] [NeZero L] : Function.Surjective (parent a L) := by
  intro x
  refine ⟨reduce (a*L) (fun i => rep x i * L),?_⟩
  rw [parent_reduce]
  have hp : par (L:ℤ) (fun i => rep x i * L) = rep x := by
    funext i
    have hl : 0 < (L:ℤ) := by exact_mod_cast NeZero.pos L
    rw [par,add_comm,Int.add_mul_ediv_right _ _ hl.ne',Int.ediv_eq_zero_of_lt (by omega)
      (by omega),zero_add]
  rw [hp,reduce_rep]

/-- Edges of the induced subgraph must lift, not just those of a spanning tree. -/
structure Lift (X : Finset (Site a)) (f : Site a → Grid) : Prop where
  sectionOn : ∀ x ∈ X, reduce a (f x) = x
  edges : ∀ x ∈ X, ∀ y ∈ X, Adj x y → Touch (f x) (f y)

def Winding (X : Finset (Site a)) : Prop := ¬ ∃ f, Lift X f

variable {X : Finset (Site a)} {f g : Site a → Grid}

lemma Lift.adj_iff (h : Lift X f) {x y : Site a} (hx : x ∈ X) (hy : y ∈ X) :
    Adj x y ↔ Touch (f x) (f y) :=
  ⟨h.edges _ hx _ hy,fun e => by simpa only [h.sectionOn x hx,h.sectionOn y hy] using
    (adj_reduce (a := a) e)⟩

lemma Lift.injOn (h : Lift X f) : Set.InjOn f X := by
  intro x hx y hy e
  exact (h.sectionOn _ hx).symm.trans ((congrArg (reduce a) e).trans (h.sectionOn _ hy))

theorem Lift.card (h : Lift X f) : (X.image f).card = X.card := card_image_of_injOn h.injOn

def block (i : ℕ) (x : Grid) : Blk := ⟨i,x⟩

lemma conn_map {α β : Type*} {T : α → α → Prop} {S : β → β → Prop} {U : Finset α}
    (h : Conn T U) (p : α → β) (hp : ∀ x ∈ U, ∀ y ∈ U, T x y → S (p x) (p y)) :
    Conn S (U.image p) := by
  refine ⟨h.1.image _,fun V hv hn hc => ?_⟩
  obtain ⟨v,hv'⟩ := hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hv hv')
  have he : U.filter (fun i => p i ∈ V) = U := by
    refine h.2 _ (filter_subset _ _) ⟨x,mem_filter.mpr ⟨hx,hv'⟩⟩ ?_
    intro b hb c hcu hn' ht
    obtain ⟨hb,hbv⟩ := mem_filter.mp hb
    exact hc _ hbv _ (mem_image_of_mem _ hcu)
      (fun hc' => hn' (mem_filter.mpr ⟨hcu,hc'⟩)) (hp _ hb _ hcu ht)
  refine Subset.antisymm hv ?_
  intro b hb
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp (he.symm ▸ hc : c ∈ U.filter (fun i => p i ∈ V))).2

theorem Lift.polymer (h : Lift X f) (hc : Conn Adj X) (hL : 0 < L) (i : ℕ) :
    IsPoly L i (X.image (block i ∘ f)) := by
  refine ⟨conn_map hc _ (fun x hx y hy ht =>
    (tch_same hL i _ _).mpr (h.edges x hx y hy ht)),?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rfl

/-- The lift is unique once one vertex is fixed. -/
theorem Lift.unique (ha : 3 ≤ a) (h : Lift X f) (k : Lift X g) (hc : Conn Adj X)
    {x : Site a} (hx : x ∈ X) (he : f x = g x) : Set.EqOn f g X := by
  have hu : X.filter (fun z => f z = g z) = X := by
    refine hc.2 _ (filter_subset _ _) ⟨x,mem_filter.mpr ⟨hx,he⟩⟩ ?_
    intro y hy z hz hn ht
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    refine hn (mem_filter.mpr ⟨hz,?_⟩)
    funext i
    apply eq_of_close (a := a) (congrFun ((h.sectionOn z hz).trans (k.sectionOn z hz).symm) i)
    have h₁ := h.edges y hy z hz ht i
    have h₂ := k.edges y hy z hz ht i
    rw [ey] at h₁
    rw [abs_le] at h₁ h₂
    rw [abs_lt]
    omega
  intro y hy
  exact (mem_filter.mp (hu.symm ▸ (show y ∈ X from hy) :
    y ∈ X.filter (fun z => f z = g z))).2

def slit (r x : Site a) : Grid := fun i => ((x i - r i).val : ℤ) + (r i).val

lemma slit_section [NeZero a] (r x : Site a) : reduce a (slit r x) = x := by
  funext i
  simp [reduce,slit]

lemma slit_bound [NeZero a] {r x y : Site a} (hx : ∀ i, x i ≠ r i) (hy : ∀ i, y i ≠ r i)
    (i : Fin 3) : |slit r x i - slit r y i| ≤ (a:ℤ) - 2 := by
  have h₁ := (x i - r i).val_lt
  have h₂ := (y i - r i).val_lt
  have h₃ : (x i - r i).val ≠ 0 := fun h => hx i (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  have h₄ : (y i - r i).val ≠ 0 := fun h => hy i (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  unfold slit
  rw [abs_le]
  omega

lemma missing (h : X.card < a) : ∃ r : Site a, ∀ x ∈ X, ∀ i, x i ≠ r i := by
  have : NeZero a := ⟨by omega⟩
  have hn (i : Fin 3) : ∃ r : ZMod a, r ∉ X.image (fun x => x i) := by
    by_contra! he
    have h₁ : (univ : Finset (ZMod a)) ⊆ X.image (fun x => x i) := fun r _ => he r
    have h₂ := (card_le_card h₁).trans card_image_le
    rw [card_univ,ZMod.card] at h₂
    omega
  choose r hr using hn
  exact ⟨r,fun x hx i he => hr i (mem_image.mpr ⟨x,hx,he⟩)⟩

theorem lift_short (h : X.card < a) :
    ∃ f, Lift X f ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ i, |f x i - f y i| ≤ (a:ℤ)-2 := by
  have : NeZero a := ⟨by omega⟩
  obtain ⟨r,hr⟩ := missing h
  have hb := fun x hx y hy => slit_bound (hr x hx) (hr y hy)
  refine ⟨slit r,⟨fun x _ => slit_section _ _,?_⟩,hb⟩
  intro x hx y hy ht i
  obtain ⟨t,ht,he⟩ := ht i
  have hc : ((slit r x i - slit r y i : ℤ) : ZMod a) = (t : ZMod a) := by
    rw [Int.cast_sub,he]
    exact congrArg₂ (· - ·) (congrFun (slit_section r x) i) (congrFun (slit_section r y) i)
  rwa [eq_of_close hc (by have := abs_le.mp (hb x hx y hy i); have := abs_le.mp ht; rw [abs_lt]; omega)]

theorem winding_size (h : Winding X) : a ≤ X.card := by
  by_contra! hn
  obtain ⟨f,hf,_⟩ := lift_short hn
  exact h ⟨f,hf⟩

end
end ConformalPhi4.Volume
