import ConformalPhi4.BMS.TaylorField
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Point evaluation on the block Sobolev space. The continuous zero-order
traces determine the field, including all its weak derivative components. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling

noncomputable section

abbrev Patch (X : Finset Blk) := BMS.Field 6 (by decide) X
abbrev Mark (X : Finset Blk) := Σ i : X, ↥(Flow.FC.cube i.val.pos)

noncomputable def value {X : Finset Blk} (p : Mark X) (φ : Patch X) :=
  fieldTrace φ p.1 (zeroIndex 2) p.2.val

lemma value_continuous {X : Finset Blk} (p : Mark X) : Continuous (value p) := by
  let L : Patch X →ₗ[ℝ] ℝ := {
    toFun := value p
    map_add' := fun φ ψ => trace_sum φ ψ p.1 (zeroIndex 2) p.2.property
    map_smul' := fun c φ => trace_scale c φ p.1 (zeroIndex 2) p.2.property }
  obtain ⟨C,_,hC⟩ := trace_bound_uniform (X := X) (hσ := by decide) (by decide : 4 ≤ 6)
  exact (L.mkContinuous C fun φ =>
    (trace_le_direction φ p.1 (zeroIndex 2) p.2.property).trans (hC φ)).continuous

lemma value_smooth {X : Finset Blk} (p : Mark X) (φ : Sm) :
    value p (restrictSmooth 6 (by decide) X φ) = (φ : E3 → ℝ) p.2.val := by
  rw [value, trace_restrictSmooth φ p.1 (zeroIndex 2) p.2.property,
    show (zeroIndex 2).val = 0 from rfl, pa_zero]

open scoped InnerProductSpace in
/-- On each block a weak derivative is uniquely determined by the
zero-order class. The open interior has full measure in the half-open block. -/
private lemma weak_unique {x : Blk} {a : MultiIndex} {u v d e : BlockL2 x}
    (hd : IsWeakJet x a u d) (he : IsWeakJet x a v e) (hu : u = v) : d = e := by
  let w := d - e
  have hi : Integrable (w : E3 → ℝ) (MeasureTheory.volume.restrict (cb x)) :=
    (Lp.memLp w).integrable (by norm_num)
  have hz : ∀ᵐ y ∂(MeasureTheory.volume.restrict (cb x)), y ∈ cubeInterior x → w y = 0 := by
    refine (cubeInterior_open x).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _) ?_
    intro g hg _ hs
    let χ : Sm := ⟨g,hg⟩
    have hp : ⟪w, smoothL2 x χ⟫_ℝ = 0 := by
      unfold w
      rw [inner_sub_left, hd χ hs, he χ hs, hu, sub_self]
    rw [CubeSobolev.pair_eq] at hp
    exact (integral_congr_ae (ae_of_all _ fun y => mul_comm (g y) (w y))).trans hp
  have hm : ∀ᵐ y ∂(MeasureTheory.volume.restrict (cb x)), y ∈ cubeInterior x := by
    rw [← restrict_cubeInterior]
    exact ae_restrict_mem (cubeInterior_open x).measurableSet
  apply sub_eq_zero.mp
  apply Lp.ext
  filter_upwards [hz, hm, Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (cb x))]
    with y hy hym hy0
  exact (hy hym).trans hy0.symm

theorem value_separates {X : Finset Blk} {φ ψ : Patch X} (h : ∀ p, value p φ = value p ψ) :
    φ = ψ := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  have htr : fieldTrace φ i (zeroIndex 2) =ᵐ[MeasureTheory.volume.restrict (cb i.val)]
      fieldTrace ψ i (zeroIndex 2) := by
    filter_upwards [ae_restrict_mem (cb_meas i.val)] with y hy
    exact h ⟨i, y, cb_sub_cube hy⟩
  have h0 : (φ.val.ofLp i).ofLp (zeroIndex 6) = (ψ.val.ofLp i).ofLp (zeroIndex 6) :=
    Lp.ext ((((fieldHasTraces φ).1 i (zeroIndex 2)).2.symm.trans htr).trans
      ((fieldHasTraces ψ).1 i (zeroIndex 2)).2)
  apply WithLp.ofLp_injective
  funext a
  exact weak_unique (φ.property.1 i a) (ψ.property.1 i a) h0

end
end ConformalQFT.Lattice.Mesh
