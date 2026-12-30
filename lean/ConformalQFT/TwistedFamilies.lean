import ConformalQFT.TwistedUnitBounds

/-! Isolate the one-object part of a connected sum. This applies to
both the reblocking and extraction families. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol)
open Cluster Polymer Extraction Reblock Ins ActBound
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option Elab.async false
local instance (priority := high) familiesEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} {ι : Type} {X : Finset (Volume.Site a)}
    {s : ι → Finset (Volume.Site a)} {I : Finset ι} {h κ b : ℝ}
    {V : Finset ι → Prop} {w : ι → ℝ}

def first (s : ι → Finset (Volume.Site a)) (I : Finset ι) (G : Finset ι → ℂ)
    (X : Finset (Volume.Site a)) :=
  ∑ i ∈ I.filter (fun i => s i = X), G {i}

lemma first_eq (G : Finset ι → ℂ) :
    first s I G X =
      ∑ C ∈ ((I.powerset.filter (Conn (tch Adj s))).filter
        (fun C => supp s C = X)).filter (fun C => C.card = 1), G C := by
  unfold first
  refine sum_bij (fun i _ => {i}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),Step.conn_singleton _ _⟩,
      by rw [supp,singleton_biUnion,he]⟩,card_singleton _⟩
  · intro i _ j _ he; simpa using he
  · intro C hC
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_filter.mp hC).2
    obtain ⟨hI,he⟩ := mem_filter.mp (mem_filter.mp hC).1
    rw [supp,singleton_biUnion] at he
    exact ⟨i,mem_filter.mpr ⟨singleton_subset_iff.mp
      (mem_powerset.mp (mem_filter.mp hI).1),he⟩,rfl⟩

lemma first_split (G : Finset ι → ℂ) :
    Extraction.act Adj s I G X - first s I G X =
      ∑ C ∈ ((I.powerset.filter (Conn (tch Adj s))).filter
        (fun C => supp s C = X)).filter (fun C => C.card ≠ 1), G C := by
  rw [Extraction.act,first_eq,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not]
  congr!

lemma sum_bound {G : Sm → Finset ι → ℂ}
    (hz : ∀ C ⊆ I, ¬ V C → ∀ φ, G φ C = 0)
    (hj : ∀ C ⊆ I, V C → C.Nonempty →
      NineBound h κ (supp s C) (fun φ => G φ C) (b * ∏ i ∈ C, w i)) :
    NineBound h κ X (fun φ => Extraction.act Adj s I (G φ) X) (b * nact Adj s I V w X) := by
  unfold nact Extraction.act
  rw [mul_sum]
  apply summation
  intro C hC
  obtain ⟨⟨hc,ht⟩,he⟩ := by simpa only [mem_filter,mem_powerset] using hC
  by_cases hv : V C
  · rw [if_pos hv]
    exact he ▸ hj C hc hv ht.1
  simp only [if_neg hv,mul_zero,hz C hc hv]
  exact zero h κ X

lemma tail_bound {G : Sm → Finset ι → ℂ} (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ C ⊆ I, ¬ V C → ∀ φ, G φ C = 0)
    (hj : ∀ C ⊆ I, V C → 2 ≤ C.card →
      NineBound h κ (supp s C) (fun φ => G φ C) (b * ∏ i ∈ C, w i)) :
    NineBound h κ X (fun φ => Extraction.act Adj s I (G φ) X - first s I (G φ) X)
      (b * nact Adj s I V w X) := by
  simp_rw [first_split]
  unfold nact Extraction.act
  rw [mul_sum]
  let z (C : Finset ι) := b * (if V C then ∏ i ∈ C, w i else 0)
  refine mono (summation _ (w := z) ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro C hC
    obtain ⟨⟨⟨hc,ht⟩,he⟩,hn⟩ := by simpa only [mem_filter,mem_powerset] using hC
    by_cases hv : V C
    · simp only [z,if_pos hv]
      have := card_pos.mpr ht.1
      exact he ▸ hj C hc hv (by omega)
    simp only [z,if_neg hv,mul_zero,hz C hc hv]
    exact zero h κ X
  intro C _ _
  exact mul_nonneg hb (ite_nonneg (prod_nonneg fun i _ => hw i) le_rfl)

lemma prod_difference {R : Type} [CommRing R] {C : Finset (Finset (Volume.Site a))}
    {x : Volume.Site a} (hd : PW (Apart Adj) id C) {F G : Pol a R}
    (hh : ∀ Y, x ∉ Y → F Y = G Y) :
    (∏ Y ∈ C, F Y) - ∏ Y ∈ C, G Y =
      if x ∈ Polymer.U C then ∏ Y ∈ C, (if x ∈ Y then F Y - G Y else G Y) else 0 := by
  split
  · rename_i hx
    obtain ⟨X,hX,hx⟩ := mem_U.mp hx
    have hm (Y) (hy : Y ∈ C.erase X) : x ∉ Y :=
      fun hxy => hd Y (mem_of_mem_erase hy) X hX (ne_of_mem_erase hy) x hxy x hx (Volume.adj_refl x)
    have h₁ : (∏ Y ∈ C.erase X, F Y) = ∏ Y ∈ C.erase X, G Y :=
      prod_congr rfl fun Y hy => hh _ (hm Y hy)
    have h₂ : (∏ Y ∈ C.erase X, (if x ∈ Y then F Y - G Y else G Y)) = ∏ Y ∈ C.erase X, G Y :=
      prod_congr rfl fun Y hy => if_neg (hm Y hy)
    rw [← mul_prod_erase C F hX,← mul_prod_erase C G hX,← mul_prod_erase _ _ hX,
      if_pos hx,sub_mul,h₁,h₂]
  rename_i hx
  exact sub_eq_zero.mpr (prod_congr rfl fun Y hy => hh Y fun h => hx (mem_U.mpr ⟨Y,hy,h⟩))

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
