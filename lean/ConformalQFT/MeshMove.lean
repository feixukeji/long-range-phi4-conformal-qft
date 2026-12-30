import ConformalQFT.MeshProjection
import ConformalPhi4.BMS.Regularity

/-! Integer translations of the mesh potential and pair interaction.
The continuous traces agree at every interior site, and simultaneous
translation of an ordered pair preserves its displacement. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.StepReg.Move

variable {L H σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {t : Site}
    {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ (tr t X)}

private lemma sites_move (H : ℕ) (b t z : Site) :
    z ∈ sites H b ↔ z + H • t ∈ sites H (b + t) := by
  simp only [mem_sites, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, mul_add, add_sub_add_right_eq_sub]

theorem trace_move (hH : Odd H) (h : Rel t φ ψ) (x : X) (y : tr t X)
    (he : y.val = translateBlock t x.val) (a : {a // a ∈ mi 2}) {z : Site}
    (hz : z ∈ sites H x.val.pos) :
    fieldTrace ψ y a (point H (z + H • t)).ofLp = fieldTrace φ x a (point H z).ofLp := by
  have hz' : z + H • t ∈ sites H y.val.pos := by
    rw [he]
    exact (sites_move H x.val.pos t z).mp hz
  have hi : (point H (z + H • t)).ofLp ∈ cubeInterior y.val := by
    intro j _
    have hb : |(point H (z + H • t)).ofLp j - (y.val.pos j : ℝ)| < 1/2 :=
      (in_block hH _ _).mp hz' j
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    constructor <;> linarith
  have hc : Continuous (GridShift.back t) := by
    change Continuous (fun v : E3 => v - (embed t).ofLp)
    fun_prop
  have hm : MapsTo (GridShift.back t) (cubeInterior y.val) (Flow.FC.cube x.val.pos) := by
    intro v hv
    apply cb_sub_cube
    rw [← GridShift.mem, ← he]
    exact cubeInterior_subset_cb _ hv
  have ha := h.trace x y he a
  rw [← restrict_cubeInterior] at ha
  have heq := Measure.eqOn_open_of_ae_eq ha (cubeInterior_open y.val)
    (((fieldHasTraces ψ).1 y a).1.mono ((cubeInterior_subset_cb _).trans cb_sub_cube))
    (((fieldHasTraces φ).1 x a).1.comp hc.continuousOn hm)
  refine (heq hi).trans (congrArg (fieldTrace φ x a) ?_)
  rw [add_comm z, point_translate hH, WithLp.ofLp_add]
  exact add_sub_cancel_left (embed t).ofLp (point H z).ofLp

theorem potential_move (hH : Odd H) (h : Rel t φ ψ) (g m : ℂ) (c : ℝ) :
    meshPotential H ∅ g m c ψ = meshPotential H ∅ g m c φ := by
  simp only [meshPotential, sampleSet, Finset.sdiff_empty]
  refine GridShift.sum_shift (a := t) (X := X) _ _ fun x => congrArg (· / (H:ℂ)^3) ?_
  symm
  refine Finset.sum_equiv (Equiv.addRight (H • t)) (sites_move H x.val.pos t) fun z hz => ?_
  exact congrArg (onsite g m c) (trace_move hH h x ⟨_, Finset.mem_image_of_mem _ x.property⟩
    rfl (zeroIndex 2) hz).symm

private lemma siteBlock_move (hH : Odd H) (t : Site) (i : ℕ) (z : Site) :
    siteBlock H i (z + H • t) = translateBlock t (siteBlock H i z) := by
  refine Blk.ext rfl ?_
  exact (mem_sites_iff_index hH _ _).mp ((sites_move H (blockIndex H z) t z).mp
    ((mem_sites_iff_index hH _ _).mpr rfl))

private lemma read_move (hH : Odd H) (hL : 0 < L) (h : Rel t φ ψ) {i : ℕ}
    (hp : IsPoly L i X) {z : Site} (hz : siteBlock H i z ∈ X) :
    readSite H ψ (z + H • t) = readSite H φ z := by
  have hz' : siteBlock H i (z + H • t) ∈ tr t X := by
    rw [siteBlock_move hH]
    exact Finset.mem_image_of_mem _ hz
  unfold readSite
  rw [QEstimate.inside ((poly hL t).mpr hp) ⟨_, hz'⟩ (siteBlock_point hH i _),
    QEstimate.inside hp ⟨_, hz⟩ (siteBlock_point hH i _)]
  exact trace_move hH h ⟨_, hz⟩ ⟨_, hz'⟩ (siteBlock_move hH t i z) (zeroIndex 2)
    ((mem_sites_iff_index hH _ _).mpr rfl)

theorem q_move (hH : Odd H) (hL : 0 < L) (h : Rel t φ ψ) (i : ℕ) (g : ℂ)
    (C : Site → ℝ) (w : Kernels) : meshQ H L i g C w ψ = meshQ H L i g C w φ := by
  simp only [meshQ, poly hL]
  split_ifs with hp
  swap
  · rfl
  refine congrArg (fun r : ℂ => g^2 * r / (H:ℂ)^6) ?_
  symm
  refine Finset.sum_equiv (Equiv.addRight (H • t, H • t)) ?_ ?_
  · intro p
    have hs : pairSupport H i (p + (H • t, H • t)) = tr t (pairSupport H i p) := by
      simp only [pairSupport, Prod.fst_add, Prod.snd_add, siteBlock_move hH, tr,
        Finset.image_insert, Finset.image_singleton]
    rw [pairs_mem hH, pairs_mem hH, Equiv.coe_addRight, hs, (BMS.Order.StepReg.Move.inj t).eq_iff]
  · intro p hp'
    have hs := (pairs_mem hH p).mp hp'
    have hx : siteBlock H i p.1 ∈ X := by rw [← hs]; simp [pairSupport]
    have hy : siteBlock H i p.2 ∈ X := by rw [← hs]; simp [pairSupport]
    simp only [pairValue, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add,
      add_sub_add_right_eq_sub, read_move hH hL h hp hx, read_move hH hL h hp hy]

end ConformalQFT.Lattice.Mesh
