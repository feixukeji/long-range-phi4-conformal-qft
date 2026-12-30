import ConformalPhi4.Volume.Growth

/-! Scalar extraction stability on a finite quotient. First expand the
differences, then put each selected exponential on its own block. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Classical

local instance (priority := high) scalarEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} {X Y : Finset (Site a)} {κ : ℝ}

lemma Growth.differences {ι : Type} (S : Finset ι)
    {v : Sm → ℂ} {F : Sm → ι → ℂ}
    (h : ∀ T ⊆ S, Growth κ X (fun φ => v φ * ∏ i ∈ T, F φ i)) :
    Growth κ X (fun φ => v φ * ∏ i ∈ S, (F φ i - 1)) := by
  simp only [prod_sub,prod_const_one,mul_one,mul_sum]
  apply Growth.sum
  intro T _
  simp only [mul_left_comm (v _) ((-1:ℂ)^T.card)]
  exact (h _ sdiff_subset).const_mul _

lemma Growth.blocks {f : Sm → Site a → ℂ} (h : ∀ i ∈ X, ∀ φ ∈ DCutoff.periodicSet a,
    ‖f φ i‖ ≤ 4 * siteG κ φ i) :
    Growth κ X (fun φ => Extraction.wt (f φ) X) := by
  refine ⟨4^X.card,by positivity,fun φ hp => ?_⟩
  dsimp only [Extraction.wt]
  rw [norm_prod,reg,← prod_const,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => h i hi φ hp)

lemma swap_support {ι : Type} (X : Finset ι) (S : Finset (Finset ι))
    (A : Finset ι → Finset ι) (ha : ∀ W ∈ S, A W ⊆ X) (f : Finset ι → ι → ℂ) :
    (∏ W ∈ S, Extraction.wt (f W) (A W)) =
    ∏ i ∈ X, ∏ W ∈ S.filter (fun W => i ∈ A W), f W i := by
  simp only [prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun W hw => ?_
  rw [← prod_filter,show X.filter (fun i => i ∈ A W) = A W by
    ext i; rw [mem_filter]; exact and_iff_right_of_imp (fun hi => ha W hw hi)]
  rfl

variable {S : Finset (Finset (Site a))} {v : Sm → Site a → ℂ}
    {F : Sm → Finset (Site a) → Site a → ℂ}

def StableBlocks (κ : ℝ) (S : Finset (Finset (Site a))) (v : Sm → Site a → ℂ)
    (F : Sm → Finset (Site a) → Site a → ℂ) :=
  ∀ i : Site a, ∀ T ⊆ S.filter (fun W => i ∈ W), ∀ φ ∈ DCutoff.periodicSet a,
    ‖v φ i * ∏ W ∈ T, F φ W i‖ ≤ 4 * siteG κ φ i

theorem StableBlocks.jp (h : StableBlocks κ S v F) (Y : Finset (Site a)) :
    Growth κ Y (fun φ => Extraction.wt (v φ) Y * Jp Adj (F φ) S Y) := by
  unfold Jp Extraction.act
  simp only [mul_sum]
  apply Growth.sum
  intro C hc
  have hm := mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have hs (W) (hw : W ∈ C) : W ⊆ Y := by
    rw [← (mem_filter.mp hc).2]
    exact fun i hi => mem_biUnion.mpr ⟨W,hw,hi⟩
  apply Growth.differences C (v := fun φ => Extraction.wt (v φ) Y) (F := fun φ W => Extraction.wt (F φ W) W)
  intro T ht
  have he (φ) := swap_support Y T id (fun W hw => hs W (ht hw)) (F φ)
  simp only [id_eq] at he
  simp only [he]
  simp only [Extraction.wt,← prod_mul_distrib]
  refine Growth.blocks (f := fun φ i => v φ i * ∏ W ∈ T.filter (fun W => i ∈ W), F φ W i) ?_
  exact fun i _ => h i _ (filter_subset_filter _ (ht.trans hm))

theorem StableBlocks.outside (h : StableBlocks κ S v F)
    (hn : ∀ φ W i, F φ W i ≠ 0) (Y : Finset (Site a)) (T : Finset (Finset (Site a)))
    (ht : T ⊆ S) (hx : ∀ W ∈ T, W ⊆ X) :
    Growth κ (X \ Y) (fun φ => Extraction.wt (newW (v φ) (F φ) S) (X \ Y) *
      ∏ W ∈ T, (Extraction.wt (fun i => (F φ W i)⁻¹) (W \ Y) - 1)) := by
  apply Growth.differences T (v := fun φ => Extraction.wt (newW (v φ) (F φ) S) (X \ Y)) (F := fun φ W => Extraction.wt (fun i => (F φ W i)⁻¹) (W \ Y))
  intro R hr
  have he (φ) := swap_support (X \ Y) R (fun W => W \ Y)
    (fun W hw => sdiff_subset_sdiff (hx W (hr hw)) (Subset.refl _)) (fun W i => (F φ W i)⁻¹)
  simp only [he]
  simp only [Extraction.wt,← prod_mul_distrib]
  refine Growth.blocks (f := fun φ i => newW (v φ) (F φ) S i *
    ∏ W ∈ R.filter (fun W => i ∈ W \ Y), (F φ W i)⁻¹) ?_
  intro i hi φ hp
  have hs : R.filter (fun W => i ∈ W \ Y) ⊆ S.filter (fun W => i ∈ W) := by
    intro W hw
    exact mem_filter.mpr ⟨ht (hr (mem_filter.mp hw).1),(mem_sdiff.mp (mem_filter.mp hw).2).1⟩
  have e : newW (v φ) (F φ) S i = v φ i * ∏ W ∈ S.filter (fun W => i ∈ W), F φ W i := by
    unfold newW; congr!
  rw [e,mul_assoc,prod_inv_distrib,← prod_sdiff (f := fun W => F φ W i) hs,
    mul_inv_cancel_right₀ (prod_ne_zero_iff.mpr (fun W _ => hn φ W i))]
  exact h i _ sdiff_subset φ hp

theorem StableBlocks.extract (h : StableBlocks κ S v F) (hn : ∀ φ W i, F φ W i ≠ 0)
    {K : Sm → Pol a ℂ} (hk : ∀ Y, Growth κ Y (fun φ => K φ Y)) (Λ X : Finset (Site a)) :
    Growth κ X (fun φ => extr Adj Λ (v φ) (K φ) (F φ) (fun W i => (F φ W i)⁻¹) S X) := by
  unfold extr Extraction.act
  apply Growth.sum
  intro C hc
  have hs := (mem_filter.mp hc).2
  have ht := mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have hu : U C.toLeft ⊆ X := by
    intro i hi
    obtain ⟨Y,hY,hy⟩ := mem_U.mp hi
    rw [← hs]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hY,hy⟩
  have hw : C.toRight ⊆ S := fun _ hW => inr_mem_disjSum.mp (ht (mem_toRight.mp hW))
  have hw' (W) (hW : W ∈ C.toRight) : W ⊆ X := by
    rw [← hs]
    exact fun i hi => mem_biUnion.mpr ⟨_,mem_toRight.mp hW,hi⟩
  by_cases hv : Valid Adj C
  · let L := fun Y φ => Kt Adj (v φ) (K φ) (F φ) S Y
    have hl (Y) : Growth κ Y (L Y) := (hk Y).sub (h.jp Y)
    have h₁ := Growth.prod C.toLeft hv.1 (f := L) (fun Y _ => hl Y)
    have h₂ := h.outside hn (U C.toLeft) C.toRight hw hw'
    have he := h₂.mul h₁ sdiff_disjoint
    rw [sdiff_union_of_subset hu] at he
    simp only [term,if_pos hv,hs]
    convert he using 2
    exact mul_right_comm _ _ _
  simp only [term,if_neg hv]
  exact Growth.zero _ _

end
end ConformalPhi4.Volume
