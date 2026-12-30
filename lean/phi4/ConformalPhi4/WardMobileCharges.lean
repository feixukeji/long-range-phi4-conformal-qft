import ConformalPhi4.WardMobileCollect
import ConformalPhi4.WardCoverCharges
import ConformalPhi4.WardMobileMerge

/-! The four contributions to the local correction with a moving
source. Only the budget for the point depends on its coordinates. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 7200000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hy : y.lev = 0)
    (W : MobileStep A g m C B k y X j (sourceBound U.src T))
    (hT : 0 ≤ T) {s δ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : mass j ≤ T*s)
open Anchored
open PairPlan (component)
variable (hX : IsPoly P.L 0 X) (h₈ : X.card ≤ 8) (hg : δ = 0 ∨ BlockGap X {Δ₀} δ)
  (hg' : δ = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} δ)
  {v : A.RealV} (hv : Parity A (PairPlan.sign odd) v.val.val)
  {a : ℝ} (hb : Spare v.val a)
  (Q : Change F k j (sourceBound U.src T))
variable (hj : Ward1.BC j)
  (hd : δ = 0 ∨ BlockGap (cover P.L {y}) (cover P.L {Δ₀}) δ)
  {α : ℝ} (ha : |α| ≤ a) (ho : odd → α = 0)

def mobileFee (U : PairPlan P) (C T : ℝ) :=
  mobileMergePrice U T + changePrice U T * fillCap P +
    movingPrice P * coverRate P C +
    fillPrice P {Δ₀} * MobileStep.moveCost P C (sourceBound U.src T) T

lemma mobileFee_pos (U : PairPlan P) (hC : 0 < C) (T : ℝ) : 0 < mobileFee U C T := by
  have h₁ := mobileMergePrice_pos U T
  have h₂ := changePrice_nn U T
  have h₃ := fillCap_pos P
  have h₄ := movingPrice_pos P
  have h₅ := coverRate_pos P hC
  have h₆ := fill_pos P {Δ₀}
  have h₇ := MobileStep.moveCost_pos P hC (sourceBound U.src T) T
  unfold mobileFee; positivity

def mobileCorrection (c α : ℝ) (z u₀ u₁ u₂ : A.RealV) : A.RealV :=
  z + c • Q.map u₀ + -u₁ + -(α • u₂)

def mergedData (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : E3 → ℝ) (c : ℝ) (u w v : Data A) :=
  toFineLayer P.L (merge A g m k j w v) +
    c • (toFineLayer P.L (merge A g m k j u v) - toFineLayer P.L (merge A g m k 0 u v))

include G hy hT hs hs₁ ht hX h₈ hg hg' hv hb hj hd ha ho in
theorem MobileStep.charges (c d : ℝ) (w : RealAt A y) :
    ∃ z u₀ u₁ u₂ : A.RealV,
      z.val.val = mergedData A g m k j c W.u.val.val w.val.val v.val.val ∧
      u₀.val.val = contact A g m k X v.val.val ∧
      u₁.val.val = collectedSum A g m k w.val ((F.step k).free v.val).val ∧
      u₂.val.val = contact A g m (k+1) {Δ₀} (W.update c w.val).val ∧
      Charges odd s (mobileFee U C T * (2:ℝ)^(-δ/2) * a) d c
        (Anchored.size w.val) (Anchored.size (Anchored.even w.val))
        (mobileCorrection Q c α z u₀ u₁ u₂) := by
  have ht' := ht.trans (mul_le_of_le_one_right hT hs₁)
  obtain ⟨M⟩ := G.ready.operator F.critical hy rfl hj ht' hd k
  obtain ⟨Z⟩ := G.ready.operator F.critical hy rfl (located_zero X).1
    (le_rfl : mass 0 ≤ mass 0) hd k
  obtain ⟨z,hz,hz'⟩ := mobile_merge hy hj ht' hd M Z G.ready F.critical hs ht d c
    W.u w v W.even_unit W.budget.size_le hv
  obtain ⟨u₀,he₀,h₀⟩ := source_collect G hs ht hX h₈ hg hv hb Q w.val c d
  obtain ⟨u₁,he₁,h₁⟩ := cover_charges G hy hs (F.step k) hg' hv w.val c d
  obtain ⟨u₂,he₂,h₂⟩ := W.collect G hy hT hs hs₁ ht hg' w c d
  refine ⟨z,u₀,u₁,u₂,?_,he₀,he₁,he₂,
    (((hz'.add h₀).add h₁.neg).add (h₂.even_scalar ho).neg).mono hs
      (apply_nonneg _ _) (apply_nonneg _ _) ?_⟩
  · rw [hz]
    simp only [PairPlan.increment,PairPlan.difference,Submodule.coe_add,Submodule.coe_sub,
      Submodule.coe_smul_of_tower,M.formula,Z.formula,mergedData]
  have hM := mobileMergePrice_pos U T
  have hp := movingPrice_pos P
  have hR := coverRate_pos P G.cp
  have hf := fill_pos P {Δ₀}
  have hq := MobileStep.moveCost_pos P G.cp (sourceBound U.src T) T
  have hl := hb.size_le
  have hδ : 0 ≤ (2:ℝ)^(-δ/2) := by positivity
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl
    (mul_nonneg hM.le hδ)) le_rfl) (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (mul_nonneg hp.le hR.le) hδ))) (mul_le_mul_of_nonneg_right ha
    (mul_nonneg (mul_nonneg hf.le hδ) hq.le))).trans_eq ?_
  unfold mobileFee; ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
