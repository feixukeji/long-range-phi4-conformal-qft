import ConformalQFT.BridgeMark

/-! Connected sums of periodic jets, together with the tail obtained
by removing every singleton family. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Cluster Polymer Extraction Reblock ActBound
open Volume (Adj JetBd Pol Direction)
open Mesh.Quotient.Marks (first_split)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
attribute [local instance high] siteEq

variable {a : ℕ} {ι : Type} {X : Finset (Volume.Site a)}
    {s : ι → Finset (Volume.Site a)} {I : Finset ι} {h κ b : ℝ}
    {V : Finset ι → Prop} {w : ι → ℝ}

lemma sum_bound {G : Sm → Finset ι → ℂ}
    (hz : ∀ C ⊆ I, ¬ V C → ∀ φ, G φ C = 0)
    (hj : ∀ C ⊆ I, V C → C.Nonempty →
      JetBd h κ (supp s C) (fun φ => G φ C) (b * ∏ i ∈ C, w i)) :
    JetBd h κ X (fun φ => Extraction.act Adj s I (G φ) X) (b * nact Adj s I V w X) := by
  unfold nact Extraction.act
  rw [mul_sum]
  apply JetBd.sum
  intro C hC
  obtain ⟨⟨hc,ht⟩,he⟩ := by simpa only [mem_filter,mem_powerset] using hC
  by_cases hv : V C
  · rw [if_pos hv]
    exact he ▸ hj C hc hv ht.1
  simp only [if_neg hv,mul_zero,hz C hc hv]
  exact JetBd.zero h κ X

lemma tail_bound {G : Sm → Finset ι → ℂ} (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ C ⊆ I, ¬ V C → ∀ φ, G φ C = 0)
    (hj : ∀ C ⊆ I, V C → 2 ≤ C.card →
      JetBd h κ (supp s C) (fun φ => G φ C) (b * ∏ i ∈ C, w i)) :
    JetBd h κ X (fun φ => Extraction.act Adj s I (G φ) X - Mesh.Quotient.Marks.first s I (G φ) X)
      (b * nact Adj s I V w X) := by
  simp_rw [first_split]
  unfold nact Extraction.act
  rw [mul_sum]
  let z (C : Finset ι) := b * (if V C then ∏ i ∈ C, w i else 0)
  refine JetBd.mono (JetBd.sum _ (B := z) ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro C hC
    obtain ⟨⟨⟨hc,ht⟩,he⟩,hn⟩ := by simpa only [mem_filter,mem_powerset] using hC
    by_cases hv : V C
    · simp only [z,if_pos hv]
      have := card_pos.mpr ht.1
      exact he ▸ hj C hc hv (by omega)
    simp only [z,if_neg hv,mul_zero,hz C hc hv]
    exact JetBd.zero h κ X
  intro C _ _
  exact mul_nonneg hb (ite_nonneg (prod_nonneg fun i _ => hw i) le_rfl)

end
end ConformalQFT.Lattice.Bridge.Response
