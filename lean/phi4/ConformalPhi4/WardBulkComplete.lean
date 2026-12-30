import ConformalPhi4.WardBulkSeries
import Mathlib.Analysis.Normed.Group.Completeness

/-! Completeness of the actual symmetric, real remainder space under
the mixed norm. This is used only on scales with the trace bound. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}
open scoped ComplexConjugate
variable (h : s.Traces) {u : ℕ → s.Rem} (hu : Summable fun i => ‖u i‖)

include h hu in
lemma point_summable (φ : Field s.σ s.hσ X) : Summable fun n => (u n).val X φ := by
  by_cases hX : IsPoly s.L 0 X
  · choose K hK using fun n => (s.rem_class (u n)).regular X hX
    have hd : SharpDom Measure.count K := SharpDom.count h.radius h.regulator
      (hu.mul_right (s.ε^2)⁻¹) (fun n => by positivity)
      (fun n => by rw [hK]; exact point_cost _ hX)
    have ha := (integrable_count_iff.mp (hd.count_integrable φ)).of_norm
    simpa only [hK] using ha
  have hz (n) := (s.rem_class (u n)).support X hX φ
  simp only [hz]
  exact summable_zero

include h hu in
lemma series_class : RemainderClass s.L 0 s.h s.κ s.t (seriesData u) := by
  have hh : max (s.E * globalFieldNorm s.L 0 0 s.h s.κ (seriesData u))
      (globalZeroNorm s.L 0 0 s.t (seriesData u)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (series_bound h hu)
  refine ⟨?_,⟨?_,?_,?_⟩,fun _ hx => (local_series h hu hx).1,?_,?_,
    ne_top_of_le_ne_top hh (le_max_right _ _)⟩
  · intro Y hn φ
    unfold seriesData
    simp [fun i => (s.rem_class (u i)).support Y hn φ]
  · intro Y hy φ
    exact tsum_congr fun n => (s.rem_class (u n)).symmetry.even Y hy φ
  · intro Y hy a φ ψ hr
    exact tsum_congr fun n => (s.rem_class (u n)).symmetry.translation Y hy a φ ψ hr
  · intro Y hy i φ ψ hr
    exact tsum_congr fun n => (s.rem_class (u n)).symmetry.reflection Y hy i φ ψ hr
  · intro Y φ
    apply Complex.conj_eq_iff_im.mp
    rw [seriesData,Complex.conj_tsum]
    exact tsum_congr fun n => Complex.conj_eq_iff_im.mpr ((s.rem_class (u n)).real Y φ)
  · intro hz
    have he : s.E ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos s.pos 2)).ne'
    exact hh (by rw [hz,ENNReal.mul_top he,max_eq_left le_top])

def series (h : s.Traces) (hu : Summable fun i => ‖u i‖) : s.Rem :=
  ⟨seriesData u,series_class h hu⟩

theorem series_norm (h : s.Traces) (hu : Summable fun i => ‖u i‖) :
    ‖series h hu‖ ≤ ∑' i, ‖u i‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => norm_nonneg _)).mp
  rw [s.norm_rem]
  exact series_bound h hu

lemma series_tail (h : s.Traces) (hu : Summable fun i => ‖u i‖) (m : ℕ) :
    series h hu - ∑ i ∈ range m, u i =
      series (u := fun n => u (n+m)) h ((summable_nat_add_iff m).mpr hu) := by
  apply Subtype.ext
  funext X φ
  simp only [Submodule.coe_sub,Submodule.coe_sum,Pi.sub_apply,Finset.sum_apply,series,seriesData]
  rw [← (point_summable h hu φ).sum_add_tsum_nat_add m,add_sub_cancel_left]

abbrev NormComplete (E : Type) [NormedAddCommGroup E] := CompleteSpace E

theorem Traces.complete (h : s.Traces) : NormComplete s.Rem := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto (E := s.Rem) ?_
  intro u hu
  refine ⟨series h hu,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (tendsto_sum_nat_add fun i => ‖u i‖)
  rw [norm_sub_rev]
  exact (congrArg (fun x : s.Rem => ‖x‖) (series_tail h hu n)).trans_le (series_norm h _)

end
end ConformalPhi4.BMS.RG
