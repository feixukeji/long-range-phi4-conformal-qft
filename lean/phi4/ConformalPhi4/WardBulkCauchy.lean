import ConformalPhi4.WardBulkJetProduct

/-! A common Cauchy radius for all fields and directions.
The loss of ten counts the orders zero through nine. -/
open Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1400000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
variable {F : ℂ → Field σ hσ X → ℂ} {f : Field σ hσ X → ℂ} (H : JetChange 9 F f)
  {R M h κ : ℝ} (hh : 0 < h) (hR : 0 < R) (hm : 0 ≤ M)

namespace JetChange
include H hh hR hm

theorem jet (φ : V) (hb : ∀ z ∈ Metric.sphere (0:ℂ) R, fieldJet h (F z) φ ≤ ENNReal.ofReal M) :
    fieldJet h f φ ≤ ENNReal.ofReal (10*M/R) := by
  have he : ENNReal.ofReal (10*M/R) = ∑ _j ∈ range 10, ENNReal.ofReal (M/R) := by
    rw [mul_div_assoc,ENNReal.ofReal_mul (by norm_num),sum_const,nsmul_eq_mul]
    norm_num
  rw [he]
  unfold fieldJet activityJet
  refine sum_le_sum fun j hj => ?_
  have hn : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  let c := h^j / (j.factorial:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hc' : 0 ≤ c⁻¹*M := by positivity
  have h₀ (z) (hz : z ∈ Metric.sphere (0:ℂ) R) := sharp_le_of_fieldJet hh (hb z hz) hn
  unfold sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  let w := fun k : Fin j => (v k).val
  let g (z) := iteratedFDeriv ℝ j (F z) φ w
  have hd : Differentiable ℂ g := H.entire.diff j hn φ w
  have ht : ‖_root_.deriv g 0‖ ≤ c⁻¹*M/R := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd.diffContOnCl ?_
    exact fun z hz => (ENNReal.ofReal_le_ofReal_iff hc').mp
      ((sharp_eval_le _ w (fun k => (v k).property)).trans (h₀ z hz))
  have he' : _root_.deriv g 0 = iteratedFDeriv ℝ j f φ w := (H.deriv j hn φ w).deriv
  rw [he'] at ht
  change ENNReal.ofReal c * ENNReal.ofReal ‖iteratedFDeriv ℝ j f φ w‖ ≤ _
  rw [← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ht hc.le).trans_eq
    (by field_simp))

theorem field (hb : ∀ z ∈ Metric.sphere (0:ℂ) R, fieldNorm h κ (F z) ≤ ENNReal.ofReal M) :
    fieldNorm h κ f ≤ ENNReal.ofReal (10*M/R) := by
  refine iSup_le fun φ => ENNReal.div_le_of_le_mul ?_
  have hg : 0 < largeReg κ φ := Real.exp_pos _
  have ht (z) (hz : z ∈ Metric.sphere (0:ℂ) R) :
      fieldJet h (F z) φ ≤ ENNReal.ofReal (M*largeReg κ φ) := by
    rw [ENNReal.ofReal_mul hm]
    exact (fieldJet_le_fieldNorm_mul _ _ _ _).trans (mul_le_mul_of_nonneg_right (hb z hz) zero_le)
  exact (H.jet hh hR (by positivity) φ ht).trans_eq (by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)

end JetChange
end
end ConformalPhi4.BMS
