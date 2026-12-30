import ConformalQFT.MeshStep

/-! The product of the omitted fine-block weights is the rescaled
potential on the sites left uncovered by the activity. -/

namespace ConformalQFT.Lattice.Mesh.Step
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical

variable {H L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}

lemma weight_subset (ho : Odd L) (hH : Odd H) (d : ℝ) (g m : ℂ) (ct : ℝ)
    (φ : BMS.Field σ hσ Z) (hu : ∀ x ∈ X, up (L := L) x ∈ Z) :
    Complex.exp (-meshPotential H ∅ g m ct (shrinkField ho d hu φ)) =
      Extraction.wt (omitted H ho d g m ct φ) X := by
  rw [meshPotential, ← Finset.sum_neg_distrib, Complex.exp_sum, Extraction.wt,
    ← Finset.prod_coe_sort X]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [omitted, dif_pos (hu _ x.property), meshPotential_single, sampleSet, Finset.sdiff_empty]
  congr 3
  refine Finset.sum_congr rfl fun z hz => ?_
  have hy := cb_sub_cube (point_in_cb hH x.val hz)
  rw [sampleValue, blockValue, pull, trace_shrinkField ho hu d φ x _ hy,
    trace_shrinkField (X := {x.val}) ho _ d φ ⟨_, Finset.mem_singleton_self x.val⟩ _ hy]

/-- Each site belongs to a unique block on its level, so deleting a
subcollection of blocks deletes exactly the corresponding sites. -/
private lemma region_complement (hH : Odd H) (hz : ∀ x ∈ Z, x.lev = 0) (hx : X ⊆ Z) :
    region H Z \ region H (Z \ X) = region H X := by
  have hdiff : ∀ x ∈ Z \ X, x.lev = 0 := fun x h => hz x (Finset.mem_sdiff.mp h).1
  have hX : ∀ x ∈ X, x.lev = 0 := fun x h => hz x (hx h)
  ext z
  rw [Finset.mem_sdiff, ← siteBlock_mem hH hz, ← siteBlock_mem hH hdiff,
    ← siteBlock_mem hH hX, ← Finset.mem_sdiff, Finset.sdiff_sdiff_eq_self hx]

theorem weight_uncovered (ho : Odd L) (hH : Odd H) (d : ℝ) (g m : ℂ) (c : ℝ)
    (φ : BMS.Field σ hσ Z) (hz : ∀ x ∈ Z, x.lev = 1) (hx : X ⊆ kids L Z) :
    Extraction.wt (omitted H ho d g m ((L:ℝ)^(-(2*d))*c) φ) (kids L Z \ X) =
    Complex.exp (-meshPotential (H*L) (region H X) (scalePower L d 4*g) (scalePower L d 2*m) c φ) := by
  have hu (x : Blk) (h : x ∈ kids L Z) : up (L := L) x ∈ Z :=
    (mem_kids ho (i := 0) hz).mp h
  have hlev (x : Blk) (h : x ∈ kids L Z) : x.lev = 0 := Nat.succ.inj (hz _ (hu x h))
  have hd (x : Blk) (h : x ∈ kids L Z \ X) := (Finset.mem_sdiff.mp h).1
  have he : region (H*L) Z \ region H (kids L Z \ X) = region H X := by
    rw [← region_kids ho hH (i := 0) hz, region_complement hH hlev hx]
  rw [← weight_subset ho hH d g m _ φ (fun x h => hu x (hd x h)),
    potential_shrink ho hH (fun x h => hlev x (hd x h)) hz, he]
  simp only [scalePower, Nat.cast_ofNat]

theorem weight_total (ho : Odd L) (hH : Odd H) (d : ℝ) (g m : ℂ) (c : ℝ)
    (φ : BMS.Field σ hσ Z) (hz : ∀ x ∈ Z, x.lev = 1) :
    Extraction.wt (omitted H ho d g m ((L:ℝ)^(-(2*d))*c) φ) (kids L Z) =
      Complex.exp (-meshPotential (H*L) ∅ (scalePower L d 4*g) (scalePower L d 2*m) c φ) := by
  simpa only [Finset.sdiff_empty, region, Finset.biUnion_empty] using
    weight_uncovered ho hH d g m c φ hz (Finset.empty_subset (kids L Z))

end ConformalQFT.Lattice.Mesh.Step
