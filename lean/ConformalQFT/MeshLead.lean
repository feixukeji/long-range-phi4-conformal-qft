import ConformalQFT.MeshStep
import ConformalPhi4.BMS.QuadraticFluct

/-! Second-order coefficient of the fluctuation step for arbitrary
integrable polynomial expansions. Only the coarse image of a fine set
is required to be connected. -/

namespace ConformalQFT.Lattice.Mesh.Step
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation

namespace LeadSum
open Finset Polymer Reblock Extraction Cluster Joint
noncomputable section
set_option maxHeartbeats 1400000

variable {L : ℕ} {Z X : Finset Blk} {P : Measure Sm}
    {w : Blk → ℂ} {K : ℂ → Finset Blk → Sm → ℂ} {p : ℂ → Blk → Sm → ℂ}

private def entry (L : ℕ) (Z : Finset Blk) (P : Measure Sm) (w : Blk → ℂ)
    (K : ℂ → Finset Blk → Sm → ℂ) (p : ℂ → Blk → Sm → ℂ) (S : Finset Label) (z : ℂ) :=
  wgt (up (L := L)) (Tch L) (kids L (nb Z)) (fun f : Sm → ℂ => ∫ ζ, f ζ ∂P) w (K z) (p z) S

private def factor (K : ℂ → Finset Blk → Sm → ℂ) (p : ℂ → Blk → Sm → ℂ) : Label → Sample :=
  Sum.elim (fun X z => K z X) (fun x z => p z x)

private lemma entry_eq {S : Finset Label} (hc : Ok (Tch L) S) :
    entry L Z P w K p S = fun z =>
      (∫ ζ, ∏ i ∈ S, factor K p i z ζ ∂P) * Extraction.wt w
        (units (up (L := L)) (kids L (nb Z)) (supp (cl (up (L := L))) S) \ occ S) := by
  funext z
  simp only [entry, wgt, if_pos hc, Pi.mul_apply, prod_apply]
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  dsimp only
  conv_rhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
  rw [prod_disjSum]
  rfl

/-- In a pair involving a `K` label the product of the two first-order
coefficients vanishes. Three or more factors start above order two. -/
private lemma entry_lead [IsProbabilityMeasure P]
    (hK : ∀ X, ∃ b, Expansion P (fun z ζ => K z X ζ) 0 b)
    (hp : ∀ x, ∃ a b, Expansion P (fun z ζ => p z x ζ) a b)
    {S : Finset Label} (hn : S.Nonempty) :
    ∃ c, Lead (entry L Z P w K p S) c ∧ (S.toLeft.Nonempty → S.card ≠ 1 → c = 0) := by
  by_cases hc : Ok (Tch L) S
  swap
  · unfold entry
    simp only [wgt, if_neg hc]
    exact ⟨0, Lead.zero, by simp⟩
  choose bK hbK using hK
  choose a b hb using hp
  let first : Label → Sm → ℂ := Sum.elim (fun _ => 0) a
  let second : Label → Sm → ℂ := Sum.elim bK b
  have hf (i : Label) : Expansion P (factor K p i) (first i) (second i) := by
    cases i with
    | inl X => exact hbK X
    | inr x => exact hb x
  rw [entry_eq hc]
  let t := Extraction.wt w
    (units (up (L := L)) (kids L (nb Z)) (supp (cl (up (L := L))) S) \ occ S)
  have hs := card_pos.mpr hn
  by_cases h₁ : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h₁
    simp only [Finset.prod_singleton]
    exact ⟨_, (hf i).average.times (differentiableAt_const t), by simp⟩
  by_cases h₂ : S.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h₂
    simp only [prod_pair hij]
    refine ⟨_, ((hf i).pair (hf j)).times (differentiableAt_const t), fun hl _ => ?_⟩
    obtain ⟨X, hx⟩ := hl
    rcases mem_insert.mp (mem_toLeft.mp hx) with rfl | he
    · simp [first]
    · obtain rfl := mem_singleton.mp he
      simp [first]
  have hh := Expansion.many S (by omega) fun i _ => hf i
  exact ⟨_, hh.times (differentiableAt_const t), by simp⟩

private lemma complete_weight (ho : Odd L) (hz : IsPoly L 1 Z)
    (he : X.image (up (L := L)) = Z) (w : Blk → ℂ) (c : ℂ) :
    Extraction.wt w X * c * Extraction.wt w (kids L Z \ X) = Extraction.wt w (kids L Z) * c := by
  have hsub : X ⊆ kids L Z := fun _ hx =>
    (mem_kids ho (i := 0) hz.2).mpr (he ▸ mem_image_of_mem _ hx)
  unfold Extraction.wt
  rw [mul_right_comm, ← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]

private lemma left_entry (ho : Odd L) (hz : IsPoly L 1 Z)
    (he : X.image (up (L := L)) = Z) {c : ℂ}
    (h : Lead (fun z => ∫ ζ, K z X ζ ∂P) (Extraction.wt w X * c)) :
    Lead (entry L Z P w K p (Quad.leftTag X)) (Extraction.wt w (kids L Z) * c) := by
  have hc : Ok (Tch L) (Quad.leftTag X) := by
    rw [Ok, Quad.lLeft, Quad.lRight]
    exact ⟨fun _ ha _ hb hn => (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim,
      disjoint_empty_left _⟩
  have ht := h.times (differentiableAt_const (Extraction.wt w (kids L Z \ X)))
  rw [complete_weight ho hz he] at ht
  unfold entry
  simp only [wgt, if_pos hc, Quad.lLeft, Quad.lRight, Quad.lSupp, Quad.lOcc, he,
    Quad.units_eq ho hz, Finset.prod_empty, Finset.prod_singleton, mul_one]
  exact ht

private lemma right_entry (ho : Odd L) (hz : IsPoly L 1 Z)
    (he : X.image (up (L := L)) = Z) {c : ℂ}
    (h : Lead (fun z => ∫ ζ, ∏ x ∈ X, p z x ζ ∂P) (Extraction.wt w X * c)) :
    Lead (entry L Z P w K p (Quad.rightTag X)) (Extraction.wt w (kids L Z) * c) := by
  have hc : Ok (Tch L) (Quad.rightTag X) := by simp [Ok, PW, U]
  have ht := h.times (differentiableAt_const (Extraction.wt w (kids L Z \ X)))
  rw [complete_weight ho hz he] at ht
  unfold entry
  simp only [wgt, if_pos hc, Quad.rLeft, Quad.rRight, Quad.rSupp, Quad.rOcc, he,
    Quad.units_eq ho hz, Finset.prod_empty, one_mul, prod_apply]
  exact ht

end
end LeadSum

open Finset Reblock Joint LeadSum in
set_option maxHeartbeats 1600000 in
theorem fluct_lead {L : ℕ} (ho : Odd L) {Z : Finset Blk} (hz : IsPoly L 1 Z)
    (P : Measure Sm) [IsProbabilityMeasure P] (w : Blk → ℂ) (K : ℂ → Finset Blk → Sm → ℂ)
    (p : ℂ → Blk → Sm → ℂ) (A B : Finset Blk → ℂ)
    (hK : ∀ X, ∃ b, Expansion P (fun z ζ => K z X ζ) 0 b)
    (hp : ∀ x, ∃ a b, Expansion P (fun z ζ => p z x ζ) a b)
    (hk : ∀ X : Finset Blk, X.image (up (L := L)) = Z →
      Lead (fun z => ∫ ζ, K z X ζ ∂P) (Extraction.wt w X * A X))
    (hb : ∀ X : Finset Blk, X.image (up (L := L)) = Z →
      Lead (fun z => ∫ ζ, ∏ x ∈ X, p z x ζ ∂P) (Extraction.wt w X * B X)) :
    let S := fun z => fluctStep L P (kids L (nb Z)) w (K z) (p z)
    (∀ Y, ∃ c, Lead (fun z => S z Y) c) ∧
    Lead (fun z => S z Z) (Extraction.wt w (kids L Z) *
      ((∑ X ∈ Quad.index L Z, A X) + (∑ X ∈ Quad.index L Z, B X))) := by
  intro S
  have hall (Y : Finset Blk) (T : Finset Label) (ht : T ∈ Quad.families L Z Y) :=
    entry_lead (L := L) (Z := Z) (w := w) hK hp (S := T) (mem_filter.mp (mem_filter.mp ht).1).2.1
  constructor
  · intro Y
    choose! b hb' _ using hall Y
    exact ⟨_, Lead.sum (Quad.families L Z Y) hb'⟩
  let b (T : Finset Label) := Extraction.wt w (kids L Z) *
    (if T.toLeft = ∅ then B (occ T) else A (occ T))
  let I := Quad.index L Z
  have hd : Disjoint (I.image Quad.leftTag) (I.image Quad.rightTag) := by
    refine Finset.disjoint_left.mpr fun T ht hu => ?_
    obtain ⟨X, _, rfl⟩ := mem_image.mp ht
    obtain ⟨Y, _, h⟩ := mem_image.mp hu
    have := congrArg Finset.toLeft h
    simp at this
  have he : (∑ T ∈ I.image Quad.leftTag ∪ I.image Quad.rightTag, b T) =
      Extraction.wt w (kids L Z) * ((∑ X ∈ I, A X) + (∑ X ∈ I, B X)) := by
    rw [sum_union hd, sum_image (fun _ _ _ _ h => by simpa using congrArg occ h),
      sum_image (fun _ _ _ _ h => by simpa using congrArg occ h), mul_add, mul_sum, mul_sum]
    simp [b]
  rw [← he]
  refine Lead.sum_subset (Quad.tags ho hz) (F := entry L Z P w K p) ?_ ?_
  · intro T ht
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨X, hx, rfl⟩ := mem_image.mp ht
      have hu := (Quad.mem_index ho hz).mp hx
      simpa [b] using left_entry (p := p) ho hz hu (hk X hu)
    · obtain ⟨X, hx, rfl⟩ := mem_image.mp ht
      have hu := (Quad.mem_index ho hz).mp hx
      simpa [b] using right_entry (K := K) ho hz hu (hb X hu)
  · intro T ht hout
    obtain ⟨hl, hc⟩ := Quad.left_outside ho hz ht hout
    obtain ⟨c, h, he'⟩ := hall Z T ht
    rwa [he' hl hc] at h

end ConformalQFT.Lattice.Mesh.Step
