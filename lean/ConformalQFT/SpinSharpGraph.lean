import ConformalQFT.SpinHighMass

/-! Edge sets for the doubled Ising expansion. An edge is indexed by
an ordered pair; paths can use it in either direction. Conditioning on
the edges of one component leaves a full powerset on its complement. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset
variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := Finset (V × V)

def inside (A : Edges V) (S : Finset V) : Edges V :=
  A.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

@[simp] lemma mem_inside {A : Edges V} {S : Finset V} {e : V × V} :
    e ∈ inside A S ↔ e ∈ A ∧ e.1 ∈ S ∧ e.2 ∈ S := mem_filter

lemma inside_sub (A : Edges V) (S : Finset V) : inside A S ⊆ A := filter_subset _ _

def Sealed (T : Edges V) (S : Finset V) : Prop :=
  ∀ e ∈ T, e.1 ∈ S ↔ e.2 ∈ S

variable [Fintype V]

noncomputable def part (T : Edges V) (x : V) : Finset V := by
  classical
  exact univ.filter fun y => ∀ S : Finset V, Sealed T S → x ∈ S → y ∈ S

variable {T A : Edges V} {x y z : V} {S : Finset V}

lemma mem_part : y ∈ part T x ↔ ∀ S : Finset V, Sealed T S → x ∈ S → y ∈ S := by
  classical
  simp [part]

@[simp] lemma self_part (T : Edges V) (x : V) : x ∈ part T x :=
  mem_part.mpr fun _ _ h => h

lemma sealed_part (T : Edges V) (x : V) : Sealed T (part T x) := by
  intro e he
  rw [mem_part, mem_part]
  exact ⟨fun h S hs hx => (hs e he).mp (h S hs hx),
    fun h S hs hx => (hs e he).mpr (h S hs hx)⟩

lemma part_symm : y ∈ part T x ↔ x ∈ part T y := by
  have go {a b : V} (h : a ∈ part T b) : b ∈ part T a := by
    by_contra hb
    have hs : Sealed T (part T a)ᶜ := by
      intro e he
      rw [mem_compl, mem_compl, sealed_part T a e he]
    exact (mem_compl.mp (mem_part.mp h _ hs (mem_compl.mpr hb))) (self_part _ _)
  exact ⟨go, go⟩

lemma part_eq (h : y ∈ part T x) : part T y = part T x := by
  apply Subset.antisymm
  · exact fun _ hz => mem_part.mp hz _ (sealed_part T x) h
  · exact fun _ hz => mem_part.mp hz _ (sealed_part T y) (part_symm.mp h)

lemma part_mono (h : T ⊆ A) (x : V) : part T x ⊆ part A x := by
  intro y hy
  exact mem_part.mp hy _ (fun e he => sealed_part A x e (h he)) (self_part _ _)

noncomputable def core (T : Edges V) (x : V) := inside T (part T x)

lemma part_core (T : Edges V) (x : V) : part (core T x) x = part T x := by
  have hi := part_mono (inside_sub T (part T x)) x
  refine Subset.antisymm hi fun y hy => mem_part.mp hy _ ?_ (self_part _ _)
  intro e he
  by_cases h : e.1 ∈ part T x
  · exact sealed_part (core T x) x e
      (mem_inside.mpr ⟨he, h, (sealed_part T x e he).mp h⟩)
  · exact iff_of_false (fun ha => h (hi ha)) (fun hb => h ((sealed_part T x e he).mpr (hi hb)))

lemma part_union (h : ∀ e ∈ A, e.1 ∉ part T x ∧ e.2 ∉ part T x) :
    part (T ∪ A) x = part T x := by
  refine Subset.antisymm (fun y hy => mem_part.mp hy _ ?_ (self_part _ _))
    (part_mono subset_union_left _)
  intro e he
  rcases mem_union.mp he with he|he
  · exact sealed_part T x e he
  · exact iff_of_false (h e he).1 (h e he).2

lemma part_extend (x : V) (T A U : Edges V) (hu : U ∈ (inside A (part T x)ᶜ).powerset) :
    part (core T x ∪ U) x = part T x := by
  apply Eq.trans _ (part_core T x)
  refine part_union fun e he => ?_
  rw [part_core]
  have hm := (mem_inside.mp (mem_powerset.mp hu he)).2
  exact ⟨mem_compl.mp hm.1, mem_compl.mp hm.2⟩

lemma core_disjoint (x : V) (T A U : Edges V) (hu : U ∈ (inside A (part T x)ᶜ).powerset) :
    Disjoint (core T x) U := by
  exact disjoint_left.mpr fun e he he' =>
    mem_compl.mp (mem_inside.mp (mem_powerset.mp hu he')).2.1 (mem_inside.mp he).2.1

lemma core_fiber (x : V) (hT : T ⊆ A) :
    (A.powerset.filter fun U => core U x = core T x) =
      (inside A (part T x)ᶜ).powerset.image (fun U => core T x ∪ U) := by
  ext U
  rw [mem_filter, mem_image, mem_powerset]
  constructor
  · rintro ⟨hu, he⟩
    have hp : part U x = part T x := by rw [← part_core U x, he, part_core]
    refine ⟨U \ core T x, mem_powerset.mpr ?_, union_sdiff_of_subset ?_⟩
    · intro e h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      have hn : e.1 ∉ part U x := fun h =>
        h2 (he ▸ (show e ∈ core U x from mem_inside.mpr ⟨h1,h,(sealed_part U x e h1).mp h⟩))
      rw [← hp]
      exact mem_inside.mpr ⟨hu h1, mem_compl.mpr hn,
        mem_compl.mpr (mt (sealed_part U x e h1).mpr hn)⟩
    · rw [← he]
      exact inside_sub _ _
  · rintro ⟨B, hb, rfl⟩
    refine ⟨union_subset ((inside_sub T _).trans hT)
      ((mem_powerset.mp hb).trans (inside_sub _ _)), ?_⟩
    rw [core, part_extend x T A B hb]
    ext e
    rw [mem_inside, mem_union]
    constructor
    · rintro ⟨h|h, h1, _⟩
      · exact h
      · exact (mem_compl.mp (mem_inside.mp (mem_powerset.mp hb h)).2.1 h1).elim
    · exact fun h => ⟨Or.inl h, (mem_inside.mp h).2⟩

theorem component_sum_le (A : Edges V) (x : V) {f g : Edges V → ℝ}
    (h : ∀ T ⊆ A, (∑ U ∈ (inside A (part T x)ᶜ).powerset, f (core T x ∪ U)) ≤
      ∑ U ∈ (inside A (part T x)ᶜ).powerset, g (core T x ∪ U)) :
    (∑ T ∈ A.powerset, f T) ≤ ∑ T ∈ A.powerset, g T := by
  have hm : ∀ T ∈ A.powerset, core T x ∈ A.powerset.image (fun U => core U x) :=
    fun _ ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to hm f, ← sum_fiberwise_of_maps_to hm g]
  refine sum_le_sum fun B hb => ?_
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hb
  have hi : Set.InjOn (fun U => core T x ∪ U) (↑(inside A (part T x)ᶜ).powerset : Set (Edges V)) := by
    intro U hu W hw he
    have h' := congrArg (· \ core T x) he
    simpa only [union_sdiff_left, sdiff_eq_self_of_disjoint (core_disjoint x T A U hu).symm,
      sdiff_eq_self_of_disjoint (core_disjoint x T A W hw).symm] using h'
  rw [core_fiber x (mem_powerset.mp hT), sum_image hi, sum_image hi]
  exact h T (mem_powerset.mp hT)

end ConformalQFT.Lattice.SpinSharp
