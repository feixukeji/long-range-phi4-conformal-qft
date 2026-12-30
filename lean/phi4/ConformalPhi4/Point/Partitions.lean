import ConformalPhi4.Point.Labels

/-! 平方零标签的复合只剩分割。平凡分割对应所有分量单独推进，
其余分割都含有严格较少的标记。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {ι E F G : Type} [DecidableEq ι] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  {s t : Finset ι} {i : ι} {Q : Finset (Finset ι)}

def parts (s : Finset ι) :=
  ((groups s).powerset.filter fun Q => labels Q = s).filter
    fun Q : Finset (Finset ι) => (Q : Set (Finset ι)).PairwiseDisjoint id

def singles (s : Finset ι) := s.image fun i => ({i} : Finset ι)

lemma piece_subset (h : Q ∈ parts s) (ht : t ∈ Q) : t.Nonempty ∧ t ⊆ s :=
  mem_groups.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp h).1).1 ht)

lemma covers (h : Q ∈ parts s) : labels Q = s := (mem_filter.mp (mem_filter.mp h).1).2

lemma singles_mem (s : Finset ι) : singles s ∈ parts s := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_groups.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hi⟩
  · ext i
    simp [labels,singles]
  intro t ht u hu htu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  simpa [Function.onFun] using htu

lemma count (h : Q ∈ parts s) : s.card = ∑ t ∈ Q, t.card := by
  rw [← covers h,labels,card_biUnion (mem_filter.mp h).2]
  rfl

lemma fewer (h : Q ∈ parts s) (hne : Q ≠ singles s) : Q.card < s.card := by
  have hle (t : Finset ι) (ht : t ∈ Q) : 1 ≤ t.card :=
    card_pos.mpr (piece_subset h ht).1
  have hlt : ∃ t ∈ Q, 1 < t.card := by
    by_contra! hh
    apply hne
    have he (t) (ht : t ∈ Q) := card_eq_one.mp (le_antisymm (hh t ht) (hle t ht))
    ext t
    constructor
    · intro ht
      obtain ⟨i,rfl⟩ := he t ht
      exact mem_image.mpr ⟨i,singleton_subset_iff.mp (piece_subset h ht).2,rfl⟩
    intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [← covers h,labels,mem_biUnion] at hi
    obtain ⟨t,ht,hi⟩ := hi
    obtain ⟨j,rfl⟩ := he t ht
    exact (mem_singleton.mp hi).symm ▸ ht
  rw [count h]
  simpa using sum_lt_sum hle hlt

lemma parts_compose (f : E → F) (g : F → G) (x : E) (v : ι → E)
    (overlap : ∀ t ⊆ s, ∀ u ⊆ s, ∀ i ∈ t, i ∈ u → ∀ y,
      g (y+mixed f x v u+mixed f x v t) - g (y+mixed f x v u) =
        g (y+mixed f x v t) - g y) :
    mixed (g ∘ f) x v s = ∑ Q ∈ parts s, mixed g (f x) (mixed f x v) Q := by
  rw [composition]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro Q hQ hn
  have ht {t} (ht : t ∈ Q) := (mem_groups.mp (mem_powerset.mp (mem_filter.mp hQ).1 ht)).2
  have h : ¬(Q : Set (Finset ι)).PairwiseDisjoint id :=
    fun h => hn (mem_filter.mpr ⟨hQ,h⟩)
  unfold Set.PairwiseDisjoint Set.Pairwise at h
  push Not at h
  obtain ⟨t,ht',u,hu,hne,hd⟩ := h
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  exact mixed_overlap _ _ _ ht' hu hne (overlap t (ht ht') u (ht hu) i hi hj)

omit [DecidableEq ι] in
lemma singles_inj : Function.Injective (fun i : ι => ({i} : Finset ι)) :=
  fun _ _ e => singleton_injective e

lemma mixed_image {κ : Type} [DecidableEq κ] (g : E → F) (x : E) (w : κ → E)
    (a : ι → κ) (ha : Function.Injective a) (s : Finset ι) :
    mixed g x w (s.image a) = mixed g x (fun i => w (a i)) s := by
  have hp : (s.image a).powerset = s.powerset.image (fun t => t.image a) := by
    ext t
    simp only [mem_powerset,mem_image]
    exact ⟨fun ht => let ⟨u,hu,he⟩ := subset_image_iff.mp ht; ⟨u,hu,he⟩,
      fun ⟨u,hu,he⟩ => he ▸ image_mono a hu⟩
  rw [mixed,mixed,coeff,coeff,hp,sum_image (by
    exact (Finset.image_injective ha).injOn)]
  refine sum_congr rfl fun t ht => ?_
  rw [← image_sdiff _ _ ha,card_image_of_injective _ ha,corners,corners,sum_image ha.injOn]

theorem partition_step (f : E → F) (g : F → G) (x : E) (v : ι → E)
    (overlap : ∀ t ⊆ s, ∀ u ⊆ s, ∀ i ∈ t, i ∈ u → ∀ y,
      g (y+mixed f x v u+mixed f x v t) - g (y+mixed f x v u) =
        g (y+mixed f x v t) - g y) :
    mixed (g ∘ f) x v s = mixed g (f x) (fun i => f (x+v i)-f x) s +
      ∑ Q ∈ (parts s).erase (singles s), mixed g (f x) (mixed f x v) Q := by
  rw [parts_compose f g x v overlap,← add_sum_erase _ _ (singles_mem s)]
  congr 1
  rw [singles,mixed_image _ _ _ _ singles_inj]
  simp_rw [mixed_single]

end
end ConformalPhi4.Point.Labels
