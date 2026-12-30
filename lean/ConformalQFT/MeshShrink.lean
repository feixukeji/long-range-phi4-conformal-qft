import ConformalQFT.MeshPotential

/-! Exact scaling of the mesh Wick potential on an arbitrary collection
of fine blocks whose parents belong to the coarse region. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling

variable {L H σ i : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}

private lemma value_inside (hx : ∀ x ∈ X, x.lev = i) (φ : BMS.Field σ hσ X) (x : X)
    {y : E3} (hy : y ∈ cb x.val) :
    fieldValue φ y = fieldTrace φ x (zeroIndex 2) y := by
  rw [fieldValue, Finset.sum_eq_single_of_mem x (Finset.mem_univ _), Set.indicator_of_mem hy]
  intro b _ hn
  exact Set.indicator_of_notMem (fun hb => Set.disjoint_left.mp
    (FSp.cb_disj hx b.property x.property (fun h => hn (Subtype.ext h))) hb hy) _

/-- Sum the potential once over the retained sites, using the trace on
the unique half-open block containing each site. -/
lemma meshPotential_eq_region (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i)
    (Y : Finset Site) (g m : ℂ) (c : ℝ) (φ : BMS.Field σ hσ X) :
    meshPotential H Y g m c φ =
      (∑ z ∈ region H X \ Y, onsite g m c (fieldValue φ (point H z).ofLp)) / (H:ℂ)^3 := by
  rw [meshPotential, ← Finset.sum_div, Finset.sdiff_eq_filter, Finset.sum_filter,
    region_sum hH hx, ← Finset.sum_coe_sort X]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sampleSet, Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [value_inside hx φ x (point_in_cb hH x.val hz), sampleValue]

private lemma retained_sites (hL : Odd L) (hH : Odd H) (hz : ∀ x ∈ Z, x.lev = i+1)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) :
    region (H*L) Z \ (region (H*L) Z \ region H X) = region H X := by
  have hsub : region H X ⊆ region (H*L) Z := by
    rw [← region_kids hL hH hz]
    intro z h
    obtain ⟨x, hx, hz'⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨x, (mem_kids hL hz).mpr (hu x hx), hz'⟩
  ext z
  simp only [Finset.mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1, hn⟩,
    fun h => ⟨hsub h, fun hn => hn.2 h⟩⟩

private lemma point_shrink (H L : ℕ) (z : Site) :
    (point (H*L) z).ofLp = (L:ℝ)⁻¹ • (point H z).ofLp := by
  rw [point, point, Nat.cast_mul, mul_inv_rev, ← smul_smul]
  rfl

private lemma value_shrink (hL : Odd L) (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i)
    (hz : ∀ x ∈ Z, x.lev = i+1) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (d : ℝ) (φ : BMS.Field σ hσ Z) {z : Site} (h : z ∈ region H X) :
    fieldValue (shrinkField hL d hu φ) (point H z).ofLp =
      (L:ℝ)^(-d) * fieldValue φ (point (H*L) z).ofLp := by
  obtain ⟨x, hmem, hsite⟩ := Finset.mem_biUnion.mp h
  have hy := point_in_cb hH x hsite
  rw [value_inside hx _ ⟨x,hmem⟩ hy, trace_shrinkField hL hu d φ _ _ (cb_sub_cube hy),
    point_shrink, value_inside hz φ ⟨_,hu x hmem⟩ (shrink_cb hL x ⟨_,hy,rfl⟩)]
  simp only [show order (zeroIndex 2).val = 0 from rfl, Nat.cast_zero, sub_zero]

private lemma onsite_shrink (hL : Odd L) (d : ℝ) (g m : ℂ) (c t : ℝ) :
    (L:ℂ)^3 * onsite g m ((L:ℝ)^(-(2*d))*c) ((L:ℝ)^(-d)*t) =
      onsite ((↑((L:ℝ)^(3-4*d):ℝ):ℂ)*g) ((↑((L:ℝ)^(3-2*d):ℝ):ℂ)*m) c t := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL.pos
  have hc : (L:ℝ)^(-(2*d)) = ((L:ℝ)^(-d))^2 := by
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  have h₂ : (L:ℝ)^(3-2*d) = (L:ℝ)^3 * ((L:ℝ)^(-d))^2 := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_ofNat, hc]
  have h₄ : (L:ℝ)^(3-4*d) = (L:ℝ)^3 * ((L:ℝ)^(-d))^4 := by
    rw [show 3-4*d = (3-2*d) + -(2*d) by ring, Real.rpow_add hp, h₂, hc]
    ring
  rw [hc, h₂, h₄]
  unfold onsite wick4 wick2
  push_cast
  ring

theorem potential_shrink (hL : Odd L) (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i)
    (hz : ∀ x ∈ Z, x.lev = i+1) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (d : ℝ) (g m : ℂ) (c : ℝ) (φ : BMS.Field σ hσ Z) :
    meshPotential H ∅ g m ((L:ℝ)^(-(2*d))*c) (shrinkField hL d hu φ) =
      meshPotential (H*L) (region (H*L) Z \ region H X) ((↑((L:ℝ)^(3-4*d):ℝ):ℂ)*g)
        ((↑((L:ℝ)^(3-2*d):ℝ):ℂ)*m) c φ := by
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.pos.ne'
  rw [meshPotential_eq_region hH hx, meshPotential_eq_region (hH.mul hL) hz,
    Finset.sdiff_empty, retained_sites hL hH hz hu, Nat.cast_mul, mul_pow,
    mul_comm ((H:ℂ)^3), ← div_div]
  congr 1
  rw [eq_div_iff (pow_ne_zero 3 hl), mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z h => ?_
  rw [value_shrink hL hH hx hz hu d φ h, onsite_shrink hL]

lemma remaining_removed (hL : Odd L) (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i)
    (hz : ∀ x ∈ Z, x.lev = i+1) (hu : ∀ x ∈ X, up (L := L) x ∈ Z) :
    remaining (H*L) (region (H*L) Z \ region H X) Z = (X.card:ℝ)/(L:ℝ)^3 := by
  have hh : (H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.pos.ne'
  rw [remaining_eq (hH.mul hL) hz, retained_sites hL hH hz hu, region_card hH hx,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_pow, ← div_div,
    mul_div_cancel_right₀ _ (pow_ne_zero 3 hh)]

end ConformalQFT.Lattice.Mesh
