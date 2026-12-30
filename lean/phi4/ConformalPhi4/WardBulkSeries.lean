import ConformalPhi4.WardActivitySeries
import ConformalPhi4.TheoremDOrbit

/-! Summation of anchored bounds over all the polymers of a bulk
variation. No completion of the spin-field model is needed. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}

lemma polymer_series {L i : ℕ} (p : ℝ) {a : Finset Blk → ℝ≥0∞}
    {b : ℕ → Finset Blk → ℝ≥0∞}
    (h : ∀ X, IsPoly L i X → a X ≤ ∑' n, b n X) :
    polymerNorm L i p a ≤ ∑' n, polymerNorm L i p (b n) := by
  refine iSup_le fun x => ?_
  let T := {X : Finset Blk // IsPoly L i X ∧ x.val ∈ X}
  let f (Y : T) (n : ℕ) := polymerWeight L p Y.val * b n Y.val
  refine le_trans (b := ∑' Y : T, ∑' n, f Y n)
    (ENNReal.tsum_le_tsum fun Y => ?_) ?_
  · unfold f
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h _ Y.property.1) zero_le
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum fun n =>
    le_iSup (fun y : {x : Blk // x.lev = i} =>
      ∑' X : {X // IsPoly L i X ∧ y.val ∈ X}, polymerWeight L p X.val * b n X.val) x

structure Traces (s : RG) : Prop where
  radius : 0 < s.h
  regulator : 0 ≤ s.κ
  bound : ∀ X, IsPoly s.L 0 X → TraceBound s.σ s.hσ X

variable (h : s.Traces) {u : ℕ → s.Rem} (hu : Summable fun i => ‖u i‖)

def seriesData (u : ℕ → s.Rem) : RemainderData s.σ s.hσ :=
  fun X φ => ∑' n, (u n).val X φ

lemma point_cost (v : s.Rem) (hX : IsPoly s.L 0 X) :
    fieldNorm s.h s.κ (v.val X) ≤ ENNReal.ofReal (‖v‖ * (s.ε^2)⁻¹) := by
  have hp := s.pos
  have he := (le_max_left _ _).trans (s.norm_rem v).symm.le
  rw [ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_inv_of_pos (by positivity),
    ← div_eq_mul_inv,ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_polymerNorm s.Lpos le_rfl hX (fun X => fieldNorm s.h s.κ (v.val X))) zero_le) he

include h hu in
theorem local_series (hX : IsPoly s.L 0 X) :
    Regular (seriesData u X) ∧
    fieldNorm s.h s.κ (seriesData u X) ≤ ∑' n, fieldNorm s.h s.κ ((u n).val X) ∧
    zeroFieldNorm s.t (seriesData u X) ≤ ∑' n, zeroFieldNorm s.t ((u n).val X) := by
  choose K hK using fun n => (s.rem_class (u n)).regular X hX
  have hd : SharpDom Measure.count K := SharpDom.count h.radius h.regulator
    (hu.mul_right (s.ε^2)⁻¹) (fun n => by positivity)
    (fun n => by rw [hK]; exact point_cost _ hX)
  obtain ⟨hr,hf,ht⟩ := hd.series (h.bound _ hX)
  simp only [hK] at hr hf ht
  exact ⟨hr,hf _ _,ht _⟩

include h hu in
theorem series_bound :
    max (s.E * globalFieldNorm s.L 0 0 s.h s.κ (seriesData u))
      (globalZeroNorm s.L 0 0 s.t (seriesData u)) ≤ ENNReal.ofReal (∑' n, ‖u n‖) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hu]
  have hf := polymer_series (a := fun X => fieldNorm s.h s.κ (seriesData u X)) (L := s.L) (i := 0) (b := fun n X => fieldNorm s.h s.κ ((u n).val X))
    0 (fun X hX => (local_series h hu hX).2.1)
  have ht := polymer_series (a := fun X => zeroFieldNorm s.t (seriesData u X)) (L := s.L) (i := 0) (b := fun n X => zeroFieldNorm s.t ((u n).val X))
    0 (fun X hX => (local_series h hu hX).2.2)
  refine max_le ((mul_le_mul_of_nonneg_left hf zero_le).trans ?_) (ht.trans ?_)
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => (le_max_left _ _).trans (s.norm_rem (u n)).symm.le
  exact ENNReal.tsum_le_tsum fun n => (le_max_right _ _).trans (s.norm_rem (u n)).symm.le

end
end ConformalPhi4.BMS.RG
