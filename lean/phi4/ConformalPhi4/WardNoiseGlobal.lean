import ConformalPhi4.WardNoiseSum

/-! The weighted analogue of the fluctuation bound. The hypotheses on
the two radii are independent and the source size is unrestricted. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  (hc : InCouplingRange A gbar (1/6) u.g u.m)
  (J : ∀ X, Activity σ hσ X) (hj : SupportedOnPolymers L 0 (fun X => J X))
  (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (J X) ≠ ⊤)
  (ht : ∀ X, zeroFieldNorm (referenceRadius L e) (J X) ≠ ⊤)
  (τ : ℂ)
variable {K₃ C₃ G₃ γ₃ p₃ : ℝ}
  (H' : LocalEstimates K₁ K₃ Kv C₃ A (2*κ) (2*κ') c γ₃ G₃ σ L hσ e gbar p₃ D M)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  {k : ℝ} (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
  (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z) (hS : Ok (Tch L) S)
open Step
attribute [local irreducible] Dg

def totalCost (L : ℕ) (h t κ K₀ CL gbar : ℝ) (J : ∀ X, Activity σ hσ X) (τ : ℂ) :=
  let N := globalFieldNorm L 0 0 h κ (fun X => J X)
  let N₀ := globalZeroNorm L 0 0 t (fun X => J X)
  (N + ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ)),
    ENNReal.ofReal K₀ * (N₀ + ENNReal.ofReal ((t/h)^9) * N) +
      ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar))

lemma star_total (h t κ K₀ : ℝ) :
    polymerNorm L 0 0 (tCost h t κ K₀ J) ≤ ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => J X) +
        ENNReal.ofReal ((t/h)^9) * globalFieldNorm L 0 0 h κ (fun X => J X)) := by
  unfold tCost starExpense
  rw [polymerNorm_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (polymerNorm_add_le L 0 0 (fun X => zeroFieldNorm t (J X))
    (fun X => ENNReal.ofReal ((t/h)^9) * fieldNorm h κ (J X))).trans_eq (by
      rw [polymerNorm_mul]; rfl)

include H hk ha hh T hc hj hf ht H' hr hg hd hs in
theorem fluct_global (hl : (4096:ℝ)^9 ≤ L) {β : ℝ} (hb : 0 ≤ β)
    (hsmall : Dg L * (price L * β) ≤ 1) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := fluct ho e D.cov M.P u J r τ
    let U := totalCost L h t κ K₀ CL gbar J τ
    let v := ENNReal.ofReal b * ENNReal.ofReal (price L * β)
    (∀ Z, Regular (F Z)) ∧
      (U.1 ≤ ENNReal.ofReal β → globalFieldNorm L 1 14 h k F ≤ v) ∧
      (U.2 ≤ ENNReal.ofReal β → globalZeroNorm L 1 14 t F ≤ v) := by
  intro h t F U v
  have h₁ (Z) := fluct_local H hk ha hh T hc J hj hf ht τ H' hr hg hd hs Z
  have hz₀ (X) (hX : ¬ IsPoly L 0 X) : (J X).toFun = fun _ => 0 := funext (hj X hX)
  refine ⟨fun Z => (h₁ Z).1,fun hU => ?_,fun hU => ?_⟩
  · refine global_charged (n := hCost h κ J)
      (d := ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) ho hl ?_ hb hU
      hsmall (fun Z _ => (h₁ Z).2.1)
    intro X hX; simp [hCost,hz₀ X hX,fieldNorm]
  · refine global_charged (n := tCost h t κ K₀ J)
      (d := ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar)) ho hl ?_ hb
      ((add_le_add (star_total J h t κ K₀) le_rfl).trans hU) hsmall (fun Z _ => (h₁ Z).2.2)
    intro X hX; simp [tCost,starExpense,hz₀ X hX,fieldNorm,zeroFieldNorm]

end
end ConformalPhi4.BMS.Joint
