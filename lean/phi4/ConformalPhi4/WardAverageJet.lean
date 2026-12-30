import ConformalPhi4.WardSharpIntegral

/-! §3.1. The integrated activity has the full mixed-direction jet bound with constant one. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {K : α → Activity σ hσ X}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

theorem sharp_le_of_fieldJet {h b : ℝ} (hh : 0 < h)
    {f : V → ℂ} {x : V} (hf : fieldJet h f x ≤ ENNReal.ofReal b) {j : ℕ} (hj : j ≤ 9) :
    sharp q (iteratedFDeriv ℝ j f x) ≤ ENNReal.ofReal ((h^j / j.factorial)⁻¹ * b) := by
  have hw : 0 < h^j / (j.factorial:ℝ) := by positivity
  have hs : ENNReal.ofReal (h^j / j.factorial) * sharp q (iteratedFDeriv ℝ j f x) ≤
      ENNReal.ofReal b := (single_le_sum (f := fun n =>
        ENNReal.ofReal (h^n / n.factorial) * sharp q (iteratedFDeriv ℝ n f x))
        (fun _ _ => zero_le) (mem_range.mpr (show j < 10 from Nat.lt_succ_of_le hj))).trans hf
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hw, mul_comm _ (ENNReal.ofReal b), ← div_eq_mul_inv]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hw).ne')
    (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  exact hs

theorem SharpDom.of_jet {h : ℝ} (hh : 0 < h)
    (hm : ∀ j ≤ 9, ∀ x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ j (K a) x) μ)
    (hd : ∀ x : V, ∃ s ∈ 𝓝 x, ∃ b : α → ℝ, Integrable b μ ∧
      (∀ a, 0 ≤ b a) ∧ ∀ a, ∀ y ∈ s, fieldJet h (K a) y ≤ ENNReal.ofReal (b a)) :
    SharpDom μ K := by
  refine ⟨hm,fun j hj x => ?_⟩
  obtain ⟨s,hs,b,hb,hb₀,hB⟩ := hd x
  exact ⟨s,hs,_,hb.const_mul ((h^j / j.factorial)⁻¹),
    fun a => mul_nonneg (by positivity) (hb₀ a),fun a y hy =>
      sharp_le_of_fieldJet hh (hB a y hy) hj⟩

namespace SharpDom
variable (H : SharpDom μ K) (B : TraceBound σ hσ X)
include H B

theorem average_jet (h : ℝ) (x : V) :
    fieldJet h (fun y => ∫ a, K a y ∂μ) x ≤ ∫⁻ a, fieldJet h (K a) x ∂μ := by
  unfold fieldJet activityJet
  rw [lintegral_finsetSum']
  · refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [(H.dominated B).interchange hj',lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
    rw [ContinuousMultilinearMap.integral_apply ((H.dominated B).integrable hj' x), ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun a => ?_)
    rw [← ofReal_norm]
    exact sharp_eval_le _ _ (fun i => (v i).property)
  · intro j hj
    have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
    refine aemeasurable_const.mul ?_
    have he (a) := ENNReal.ofReal_toReal ((K a).finiteSharp j hj' x)
    refine AEMeasurable.congr (f := fun a => ENNReal.ofReal (sharp q (iteratedFDeriv ℝ j (K a) x)).toReal) ?_ (Eventually.of_forall he)
    exact (sharp_meas (H.meas _ hj' x)).aemeasurable.ennreal_ofReal

theorem average_jet_le (h : ℝ) (x : V) {b : α → ℝ} (hb : Integrable b μ)
    (hb₀ : ∀ a, 0 ≤ b a) (hd : ∀ a, fieldJet h (K a) x ≤ ENNReal.ofReal (b a)) :
    fieldJet h (fun y => ∫ a, K a y ∂μ) x ≤ ENNReal.ofReal (∫ a, b a ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hb (Eventually.of_forall hb₀)]
  exact (H.average_jet B h x).trans (lintegral_mono hd)

end SharpDom
end
end ConformalPhi4.BMS
