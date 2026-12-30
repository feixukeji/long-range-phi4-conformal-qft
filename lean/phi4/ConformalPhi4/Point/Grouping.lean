import ConformalPhi4.Point.PinnedGas

/-! 初始标签按闭块接触关系取连通分支，每个分支的实际支集
都是合法聚合物。不同分支在聚合物意义下分离。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
open Flow Flow.FC Tiling Classical Polymer Extraction Cluster
set_option maxHeartbeats 1300000
variable {ι : Type} [DecidableEq ι] {L : ℕ} {b : ι → Blk} {s t u : Finset ι}

def meets (L : ℕ) (b : ι → Blk) := tch (Tch L) (fun i => {b i})

def initialParts (L : ℕ) (b : ι → Blk) (s : Finset ι) :=
  s.image (Cluster.comp (meets L b) s)

lemma meets_symm (L : ℕ) (b : ι → Blk) : ∀ i j, meets L b i j → meets L b j i := by
  rintro i j (he|hn)
  · exact Or.inl he.symm
  exact Or.inr fun h => hn (apart_symm (fun _ _ => tch_symm) h)

lemma initial_far (ht : t ∈ initialParts L b s) (hu : u ∈ initialParts L b s)
    (hne : t ≠ u) : Far (meets L b) t u := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact comp_far (meets_symm L b) hi hj hne

lemma initial_apart (ht : t ∈ initialParts L b s) (hu : u ∈ initialParts L b s)
    (hne : t ≠ u) : Apart (Tch L) (t.image b) (u.image b) := by
  intro x hx y hy h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact initial_far ht hu hne i hi j hj (.inr fun ha => ha _ (mem_singleton_self _)
    _ (mem_singleton_self _) h)

lemma initial_poly (ht : t ∈ initialParts L b s) (hb : ∀ i ∈ s, (b i).lev = 0) :
    IsPoly L 0 (t.image b) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have hc := conn_comp (meets_symm L b) hi
  have he := Step.conn_supp (T := Tch L) (s := fun j => {b j}) hc
    (fun _ _ => Step.conn_singleton _ _)
  have hm : ∀ a : Finset ι, supp (fun j => {b j}) a = a.image b := by
    intro a
    ext z
    simp [supp,eq_comm]
  rw [hm] at he
  refine ⟨he,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact hb _ (comp_subset _ _ hj)

lemma initial_parts (L : ℕ) (b : ι → Blk) (s : Finset ι) :
    initialParts L b s ∈ parts s := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_groups.mpr ⟨⟨i,mem_comp_self hi⟩,comp_subset _ _⟩
  · ext i
    constructor
    · intro h
      obtain ⟨t,ht,hi⟩ := mem_biUnion.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact comp_subset _ _ hi
    intro hi
    exact mem_biUnion.mpr ⟨Cluster.comp (meets L b) s i,mem_image_of_mem _ hi,mem_comp_self hi⟩
  intro t ht u hu hne
  exact disjoint_left.mpr fun i hi hi' => initial_far ht hu hne i hi i hi' (.inl rfl)

lemma product_of_parts {E : Type} [CommMonoid E] {Q : Finset (Finset ι)}
    (h : Q ∈ parts s) (f : ι → E) :
    (∏ t ∈ Q, ∏ i ∈ t, f i) = ∏ i ∈ s, f i := by
  rw [← covers h]
  exact (prod_biUnion (mem_filter.mp h).2).symm

end
end ConformalPhi4.Point.Labels
