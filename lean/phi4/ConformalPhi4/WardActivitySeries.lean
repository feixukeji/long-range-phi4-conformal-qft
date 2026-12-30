import ConformalPhi4.WardWeightedActivity
import ConformalPhi4.WardRemainderJet
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Summable activity series. Counting measure lets the existing
dominated-jet argument retain continuity in the top sharp seminorm. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Classical
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1100000
variable {σ L i : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {h κ t : ℝ} (hh : 0 < h) (hk : 0 ≤ κ) (ht : TraceBound σ hσ X)
local notation "V" => Field σ hσ X

variable {K : ℕ → Activity σ hσ X} {b : ℕ → ℝ}
  (hb : Summable b) (hb₀ : ∀ n, 0 ≤ b n)
  (hf : ∀ n, fieldNorm h κ (K n) ≤ ENNReal.ofReal (b n))

private lemma discrete_meas {E : Type} [NormedAddCommGroup E] (u : ℕ → E) :
    AEStronglyMeasurable u Measure.count :=
  continuous_of_discreteTopology.aestronglyMeasurable

include hh hk hb hb₀ hf in
lemma SharpDom.count : SharpDom Measure.count K := by
  refine .of_jet hh (fun j _ x => discrete_meas (fun a => iteratedFDeriv ℝ j (K a) x))
    (fun x => ?_)
  obtain ⟨C,hC,hy⟩ := largeReg_locally_bounded hk x
  have hi : Integrable (fun n => b n * C) Measure.count := by
    rw [integrable_count_iff]
    exact (hb.mul_right C).norm
  refine ⟨_,hy,_,hi,fun n => mul_nonneg (hb₀ _) hC,fun n y h => ?_⟩
  rw [ENNReal.ofReal_mul (hb₀ n)]
  exact (fieldJet_le_fieldNorm_mul _ _ _ _).trans
    (mul_le_mul (hf n) (ENNReal.ofReal_le_ofReal h) zero_le zero_le)

variable (dom : SharpDom Measure.count K)
include dom

lemma SharpDom.count_integrable (x : V) : Integrable (fun n => K n x) Measure.count := by
  obtain ⟨s,hs,b,hb,hb₀,h⟩ := dom.bound 0 (by decide) x
  refine hb.mono' continuous_of_discreteTopology.aestronglyMeasurable (Eventually.of_forall fun n => ?_)
  exact (ENNReal.ofReal_le_ofReal_iff (hb₀ n)).mp ((sharp_eval_le _ Fin.elim0
    (fun i => Fin.elim0 i)).trans (h n x (mem_of_mem_nhds hs)))

lemma SharpDom.series_eq :
    (fun y => ∫ n, K n y ∂Measure.count) = fun y => ∑' n, K n y := by
  funext y
  rw [integral_countable (dom.count_integrable y)]
  simp [Measure.real]

include ht in
theorem SharpDom.series :
    Regular (fun y => ∑' n, K n y) ∧
    (∀ h κ, fieldNorm h κ (fun y => ∑' n, K n y) ≤ ∑' n, fieldNorm h κ (K n)) ∧
    (∀ t, zeroFieldNorm t (fun y => ∑' n, K n y) ≤ ∑' n, zeroFieldNorm t (K n)) := by
  rw [← dom.series_eq]
  refine ⟨⟨dom.average ht,rfl⟩,fun h κ => iSup_le fun y => ?_,fun t => ?_⟩
  · have hs := dom.average_jet ht h y
    rw [lintegral_count] at hs
    apply ENNReal.div_le_of_le_mul
    rw [← ENNReal.tsum_mul_right]
    exact hs.trans (ENNReal.tsum_le_tsum fun n => fieldJet_le_fieldNorm_mul h κ (K n) y)
  have hs := dom.average_jet ht t 0
  rw [lintegral_count] at hs
  exact hs

end
end ConformalPhi4.BMS
