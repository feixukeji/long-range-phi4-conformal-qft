import ConformalPhi4.WardGapRegion

/-! Local comparison of a single linear mark and the product
of cell factors on a small cover. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)
open BMS.Spatial
variable {z : E3} (hz : z ∈ cube y.pos)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def markedPure (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) (X : Finset Blk) :=
  BMS.Unit.pureWeight (pointCell y z (A.physicalWeight g m k)) X

def markedPre (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) (X : Finset Blk) :=
  BMS.Unit.pureWeight (pointCell y z (A.preWeight g m k)) X

include hx hz in
lemma point_gap_value (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) :
    (A.markedPure g m (k+1) y z X - A.markedPre g m k y z X) X =
      fun φ => (evaluate ⟨y,hx⟩ z φ:ℂ) * A.regionGap g m k X φ := by
  funext φ
  simp only [markedPure,markedPre,Pi.sub_apply,BMS.Unit.pureWeight,if_true,
    pointCell_product _ hz hx,physical_product,pre_product,regionGap,prePotential,mul_sub]

include H hr hX hx h₈ hz in
theorem Critical.point_change (k : ℕ) :
    let w := A.markedPure g m (k+1) y z X - A.markedPre g m k y z X
    Volume.large A 0 0 P.κ w ≤ polymerWeight P.L 0 X *
      ENNReal.ofReal (traceGapPrice P * Real.sqrt ε * A.S.rg.h) ∧
    Volume.star A 0 0 w ≤ polymerWeight P.L 0 X *
      ENNReal.ofReal ((8*2^8*changePrice P)*ε^2*A.S.rg.t) := by
  intro w
  have hs (Y) (_ : IsPoly P.L 0 Y) (hY : Y ≠ X) : w Y = fun _ => 0 := by
    funext φ; simp [w,markedPure,markedPre,BMS.Unit.pureWeight,hY]
  obtain ⟨hf,ht⟩ := H.trace_gap hr hX hx h₈ hz k
  have hw : w X = _ := point_gap_value hx hz A g m k
  refine ⟨(BMS.Unit.one_polymer (r := A.S.rg.h) (q := some P.κ) hs).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le),
    (BMS.Unit.one_polymer (r := A.S.rg.t) (q := none) hs).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le)⟩
  · rw [hw]; exact hf
  · rw [hw]; exact ht

include H hr hy hz in
theorem Critical.single_point (k : ℕ) :
    let w := pointCell y z (A.physicalWeight g m k) y
    Regular w ∧
    fieldNorm A.S.rg.h P.κ w ≤ ENNReal.ofReal (growth P.c P.G 1*2*A.S.rg.h) ∧
    zeroFieldNorm A.S.rg.t w ≤ ENNReal.ofReal (2*A.S.rg.t) := by
  intro w
  let B := A.trace_bound (single_poly P.L hy).2
  have ht : w = Wick.mark (hσ := A.S.rg.hσ) (anchor y) z .linear
      (A.input g m k).g (A.input g m k).m ((A.J.D.C:E3 → ℝ) 0) :=
    funext fun φ => pointCell_eq _ _ _ φ
  obtain ⟨h₁,h₂⟩ := mark_norm (anchor y) hz .linear B A.local_est P.κp.le A.S.pos P.cp
    P.odd.pos (single_poly P.L hy) (by simp) (H.couplings hr.2.2 k)
  have hG := growth_pos P.cp P.G 1
  rw [ht,ENNReal.ofReal_mul (mul_nonneg hG.le zero_le_two),ENNReal.ofReal_mul hG.le,
    ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_comm 2 (ENNReal.ofReal A.S.rg.t)]
  rw [card_singleton,pow_one] at h₁ h₂
  exact ⟨mark_regular (anchor y) hz .linear B _ _ _,h₁,h₂⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
