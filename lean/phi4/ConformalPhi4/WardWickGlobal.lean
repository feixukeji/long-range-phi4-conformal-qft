import ConformalPhi4.WardWickBare

/-! The full polymer norm of the reference jet of the Wick column. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
variable {y : Blk} {z : E3} {j : Power} {M : FluctuationLaw D}
  {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X} {ho : Odd L}
  (T : StepLine M ho u K w y) (hy : y.lev = 0) (hz : z ∈ cube y.pos)
  (hw : (fun X => (w X).toFun) = atom y z j u.g u.m ((D.C : E3 → ℝ) 0))
local notation "parY" => up (L := L) y
variable {K₀ Kv CL A κ' c G gbar K' CL' G' : ℝ}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar 0 D M)
  (H' : LocalEstimates K₁ K' Kv CL' A (4*κ) (2*κ') c (1/8) G' σ L hσ e gbar 0 D M)
  (hk : 0 ≤ κ) (ha : 0 < κ') (hg : 0 < gbar) (hc : 0 < c)
  (hd : 0 ≤ scalingDimension e)
  (hgm : InCouplingRange A gbar (1/6) u.g u.m)

def expense (L : ℕ) (j : Power) (K₀ r v v' t CL gbar : ℝ) (a : ℝ≥0∞) :=
  ENNReal.ofReal ((L:ℝ)^5) *
    (price K₀ r v t j * ENNReal.ofReal (CL*gbar) * 2 * 2 + j.cost v' t * a)

include T hy hz hw H H' hk ha hg hc hd hgm in
theorem global_step {a : ℝ≥0∞}
    (hb : zeroFieldNorm (referenceRadius L e) (Weights.gap (X := {parY}) M u) ≤ a) :
    let t := referenceRadius L e
    let f := T.bare - lead M u y z j
    (∀ X, IsPoly L 1 X → Regular (f X)) ∧
    globalZeroNorm L 1 0 t f ≤ expense L j K₀ κ' ((D.C : E3 → ℝ) 0)
      ((D.Cp : E3 → ℝ) 0) t CL gbar a := by
  intro t f
  have hi : (parY).lev = 1 := by simp [up,hy]
  have h₁ := local_step (anchor y) hz j ho (up_single L y) H hk ha hg hc
    (single_poly L hy) (by simp) H' (w_at hw) (p_cost H hgm y)
    (single_poly L hi) hd hgm hb
  have hf : f {parY} = fun φ => term ho (up_single L y) M (w {y}) u.g u.m φ -
      predicted M u (anchor parY) ((L:ℝ)⁻¹ • z) j φ := by
    unfold f
    rw [Pi.sub_apply,bare_at T hy hw,lead_at]
    rfl
  constructor
  · intro X hx
    by_cases he : X = {parY}
    · subst X; rw [hf]; exact h₁.1
    rw [show f X = _ from single_diff T hy hw hx he]
    exact Regular.const 0
  · refine (single_cost (L := L) (i := 1) (h := t) (k := none) (p := 0)
      (y := parY) (F := f) (fun _ hx => single_diff T hy hw hx)).trans ?_
    have hv : polymerWeight L 0 {parY} = ENNReal.ofReal ((L:ℝ)^5) := by simp [polymerWeight]
    rw [hv,hf]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hh := h₁.2
    simp only [card_singleton,pow_one] at hh
    exact hh

include hy hz in
theorem lead_layer (ho : Odd L) (M : FluctuationLaw D) (u : StepInput σ hσ) (j : Power) :
    relabelRemainder L 0 1 (lead M u y z j) =
      rate L e j • atom (parentMark L y) ((L:ℝ)⁻¹ • z) j
        (Weights.next M u).1 (Weights.next M u).2 ((D.Cp : E3 → ℝ) 0) := by
  have hi : (parY).lev = 1 := by simp [up,hy]
  have hm : (L:ℝ)⁻¹ • z ∈ cube (parY).pos := shrink_cube ho y ⟨_,hz,rfl⟩
  rw [parentMark,← atom_layer (L := L) hi hm,lead]
  funext X φ
  simp only [relabelRemainder,Pi.smul_apply]
  split <;> simp

end
end ConformalPhi4.BMS.Wick
