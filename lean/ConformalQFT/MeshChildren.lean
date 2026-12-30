import ConformalQFT.MeshBlocks
import ConformalPhi4.BMSScale

/-! Exact subdivision and mesh mass for regions of blocks at a common level. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling

noncomputable def region (H : ℕ) (X : Finset Blk) := X.biUnion fun x => sites H x.pos

private lemma up_index (L : ℕ) (x : Blk) :
    (up (L := L) x).pos = blockIndex L x.pos := by
  funext j
  change (x.pos j + (L:ℤ)/2) / L = (x.pos j + ((L/2:ℕ):ℤ)) / L
  rw [show ((L/2:ℕ):ℤ) = (L:ℤ)/2 by omega]

theorem region_kids {L H i : ℕ} (hL : Odd L) (hH : Odd H) {X : Finset Blk}
    (hx : ∀ x ∈ X, x.lev = i+1) : region H (kids L X) = region (H*L) X := by
  ext z
  simp only [region, Finset.mem_biUnion, mem_kids hL hx, mem_sites_iff_index hH,
    mem_sites_iff_index (hH.mul hL), blockIndex_mul hL hH]
  constructor
  · rintro ⟨x, h, hz⟩
    exact ⟨up (L := L) x, h, by rw [hz, up_index]⟩
  · rintro ⟨x, h, hz⟩
    have he : up (L := L) ⟨i, blockIndex H z⟩ = x :=
      Blk.ext (hx x h).symm ((up_index L _).trans hz)
    exact ⟨⟨i, blockIndex H z⟩, he.symm ▸ h, rfl⟩

private lemma region_disjoint {H i : ℕ} (hH : Odd H) {X : Finset Blk}
    (hx : ∀ x ∈ X, x.lev = i) :
    (X : Set Blk).PairwiseDisjoint (fun x => sites H x.pos) := by
  intro x h y k hne
  refine Finset.disjoint_left.mpr fun z hz hz' => hne ?_
  exact Blk.ext ((hx x h).trans (hx y k).symm)
    (((mem_sites_iff_index hH _ _).mp hz).symm.trans ((mem_sites_iff_index hH _ _).mp hz'))

theorem region_card {H i : ℕ} (hH : Odd H) {X : Finset Blk} (hx : ∀ x ∈ X, x.lev = i) :
    (region H X).card = X.card*H^3 := by
  rw [region, Finset.card_biUnion (region_disjoint hH hx)]
  simp only [volume hH, Finset.sum_const, smul_eq_mul]

theorem region_sum {G : Type} [AddCommMonoid G] {H i : ℕ} (hH : Odd H) {X : Finset Blk}
    (hx : ∀ x ∈ X, x.lev = i) (f : Site → G) :
    (∑ z ∈ region H X, f z) = ∑ x ∈ X, ∑ z ∈ sites H x.pos, f z :=
  Finset.sum_biUnion (region_disjoint hH hx)

/-- Even if some deleted fine blocks lie outside the coarse region, the
loss is at most eight fine-block masses in coarse units. -/
theorem remaining_card {L H i : ℕ} (hL : Odd L) (hH : Odd H) {X Y : Finset Blk}
    (hx : ∀ x ∈ X, x.lev = i+1) (hy : ∀ y ∈ Y, y.lev = i) (h8 : Y.card ≤ 8) :
    (X.card:ℝ) - 8/(L:ℝ)^3 ≤ ((region (H*L) X \ region H Y).card:ℝ) / ((H*L:ℕ):ℝ)^3 := by
  have hb : X.card * (H*L)^3 ≤ (region (H*L) X \ region H Y).card + 8 * H^3 := by
    rw [← region_card (hH.mul hL) hx]
    refine Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ?_ _)
    rw [region_card hH hy]
    exact Nat.mul_le_mul_right _ h8
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL.pos
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have he : 8/(L:ℝ)^3 * ((H*L:ℕ):ℝ)^3 = 8 * (H:ℝ)^3 := by
    rw [Nat.cast_mul, mul_pow]
    field_simp
  rw [le_div_iff₀ (by rw [Nat.cast_mul]; positivity), sub_mul, he, sub_le_iff_le_add]
  exact_mod_cast hb

end ConformalQFT.Lattice.Mesh
