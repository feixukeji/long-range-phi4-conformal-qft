import ConformalQFT.MeshProjection
import ConformalQFT.MeshNoiseSymmetry
import ConformalPhi4.BMS.Regularity

/-! Reflection of sampled traces and mesh interactions. On an odd mesh
every sample lies in a block interior, where equality almost everywhere
of continuous traces gives equality at the sample. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Mirror

variable {L H σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {i : Fin 3}
    {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ (Mirror.mirror i X)}

private lemma point_mirror (H : ℕ) (i : Fin 3) (z : Site) :
    (point H (reflectSite i z)).ofLp = reflectE i (point H z).ofLp := by
  funext j
  change (H:ℝ)⁻¹ * (reflectSite i z j : ℝ) =
    if j = i then -((H:ℝ)⁻¹ * (z j : ℝ)) else (H:ℝ)⁻¹ * (z j : ℝ)
  unfold reflectSite
  split <;> simp

private lemma mem_sites_mirror (i : Fin 3) (x : Blk) (z : Site) :
    reflectSite i z ∈ sites H (reflectBlock i x).pos ↔ z ∈ sites H x.pos := by
  rw [mem_sites, mem_sites]
  refine forall_congr' fun j => ?_
  by_cases hj : j = i
  · simp only [reflectBlock, reflectSite, if_pos hj, mul_neg, neg_sub_neg, abs_sub_comm]
  · simp only [reflectBlock, reflectSite, if_neg hj]

theorem trace_mirror (hH : Odd H) (h : Rel i φ ψ) (x : X) (y : Mirror.mirror i X)
    (he : y.val = reflectBlock i x.val) (a : {a // a ∈ mi 2}) {z : Site} (hz : z ∈ sites H x.val.pos) :
    fieldTrace ψ y a (point H (reflectSite i z)).ofLp =
      (-1:ℝ)^(a.val i) * fieldTrace φ x a (point H z).ofLp := by
  have ht := h.trace x y he a
  rw [← restrict_cubeInterior] at ht
  have hc : Continuous (reflectE i) := by
    apply continuous_pi
    intro j
    simp only [reflectE_apply]
    split_ifs <;> fun_prop
  have hm : MapsTo (reflectE i) (cubeInterior y.val) (cubeInterior x.val) := by
    rw [mapsTo_iff_subset_preimage, Mirror.interior, he]
  have hs (b : Blk) : cubeInterior b ⊆ Flow.FC.cube b.pos :=
    (cubeInterior_subset_cb b).trans cb_sub_cube
  have eq := Measure.eqOn_open_of_ae_eq ht (cubeInterior_open y.val)
    (((fieldHasTraces ψ).1 y a).1.mono (hs y.val))
    (continuousOn_const.mul ((((fieldHasTraces φ).1 x a).1.mono (hs x.val)).comp hc.continuousOn hm))
  have hp : reflectE i (point H z).ofLp ∈ cubeInterior y.val := by
    rw [he, ← Mirror.interior, Set.mem_preimage, Mirror.invol]
    intro j _
    have hj : |point H z j - (x.val.pos j:ℝ)| < 1/2 := (in_block hH _ _).mp hz j
    rw [abs_lt] at hj
    change (x.val.pos j:ℝ) - 1/2 < point H z j ∧ point H z j < (x.val.pos j:ℝ) + 1/2
    constructor <;> linarith
  rw [point_mirror]
  simpa only [Mirror.invol] using eq hp

theorem potential_mirror (hH : Odd H) (h : Rel i φ ψ) (g m : ℂ) (c : ℝ) :
    meshPotential H ∅ g m c ψ = meshPotential H ∅ g m c φ := by
  simp only [meshPotential, sampleSet, Finset.sdiff_empty]
  refine Mirror.sum_mirror _ _ fun x => ?_
  refine congrArg (· / (H:ℂ)^3) (Eq.symm ?_)
  refine Finset.sum_bijective (reflectSite i) (reflectSite_involutive i).bijective
    (fun z => (mem_sites_mirror i x.val z).symm) fun z hz => ?_
  have ht := trace_mirror hH h x ⟨_, (Mirror.mem i _ _).mpr x.property⟩ rfl (zeroIndex 2) hz
  simp only [zeroIndex, Pi.zero_apply, pow_zero, one_mul] at ht
  exact congrArg (onsite g m c) ht.symm

private lemma siteBlock_mirror (hH : Odd H) (i : Fin 3) (j : ℕ) (z : Site) :
    siteBlock H j (reflectSite i z) = reflectBlock i (siteBlock H j z) := by
  refine Blk.ext rfl ((mem_sites_iff_index hH _ _).mp ?_)
  exact (mem_sites_mirror i (siteBlock H j z) z).mpr ((mem_sites_iff_index hH _ _).mpr rfl)

private lemma read_mirror (hH : Odd H) (h : Rel i φ ψ) {j : ℕ} (hp : IsPoly L j X)
    {z : Site} (hz : z ∈ region H X) : readSite H ψ (reflectSite i z) = readSite H φ z := by
  obtain ⟨b, hb, hz'⟩ := Finset.mem_biUnion.mp hz
  let x : X := ⟨b, hb⟩
  let y : Mirror.mirror i X := ⟨_, (Mirror.mem i b X).mpr hb⟩
  have hr := (mem_sites_mirror i b z).mpr hz'
  rw [readSite, readSite, QEstimate.inside ((Mirror.poly i).mpr hp) y (point_in_cb hH _ hr),
    QEstimate.inside hp x (point_in_cb hH _ hz')]
  simpa only [zeroIndex, Pi.zero_apply, pow_zero, one_mul] using
    trace_mirror hH h x y rfl (zeroIndex 2) hz'

theorem q_mirror (hH : Odd H) (h : Rel i φ ψ) (j : ℕ) (g : ℂ) (C : Site → ℝ) (w : Kernels)
    (hC : ∀ z, C (reflectSite i z) = C z) (hw : ∀ p z, w p (reflectSite i z) = w p z) :
    meshQ H L j g C w ψ = meshQ H L j g C w φ := by
  simp only [meshQ, Mirror.poly]
  split
  swap
  · rfl
  rename_i hp
  let r := fun p : Site × Site => (reflectSite i p.1, reflectSite i p.2)
  have hr : Function.Involutive r := fun _ =>
    Prod.ext (reflectSite_involutive i _) (reflectSite_involutive i _)
  have hm (p : Site × Site) : p ∈ pairs H j X ↔ r p ∈ pairs H j (Mirror.mirror i X) := by
    have he : pairSupport H j (r p) = Mirror.mirror i (pairSupport H j p) := by
      simp only [pairSupport, r, siteBlock_mirror hH, Mirror.mirror, Finset.image_insert,
        Finset.image_singleton]
    rw [pairs_mem hH, pairs_mem hH, he, (Mirror.injX i).eq_iff]
  have hsum : (∑ p ∈ pairs H j X, pairValue H w C φ p) =
      ∑ p ∈ pairs H j (Mirror.mirror i X), pairValue H w C ψ p := by
    refine Finset.sum_bijective r hr.bijective hm fun p hmem => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hmem).1
    simp only [r, pairValue, read_mirror hH h hp ha, read_mirror hH h hp hb,
      ← reflectSite_sub, wickPair, hC, hw]
  rw [hsum]

end ConformalQFT.Lattice.Mesh
