import ConformalPhi4.WardFillOrbit
import ConformalPhi4.WardTransportMain

/-! Restore the ordinary weight of the contact correction on the
actual path. The preceding free step supplies weight one uniformly, so
the restriction and enlargement can be combined without an extra step. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable {B₀ : Finset Blk} (hb : IsPoly P.L 0 B₀)
  (hy : y.lev = 0) (he : P.A*ε ≤ 1) (hu : UnitsSmall P ε)
variable (hm : ModeReady P ε) (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (E : Operators A g m C B k y)

include H hm hC hstep in
theorem free_spare (v : A.V y) :
    let F := (E.free v).val
    let a := ENNReal.ofReal (2*C)
    large A 0 1 P.κ F ≤ a * ENNReal.ofReal (Anchored.size v) ∧
    max (star A 0 1 F) (ENNReal.ofReal (ε^2) * large A 0 1 P.κ F) ≤
      a * ENNReal.ofReal (A.combined v) := by
  intro F a
  have hv : values (A.representative v) = v.val := rep_eq v
  obtain ⟨K,T,hK,hf,ht⟩ := hstep A g m H k y (A.representative v)
    (rep_support v) (rep_anchor v) (by rw [rep_eq]; exact (Anchored.spec v).field)
    (by rw [rep_eq]; exact (Anchored.spec v).star)
  have ho : F = relabelRemainder P.L 0 1 T.marked := by
    have hh := oneMark_zero H T hK (rep_support v)
    rw [hv] at hh
    rw [show F = _ from E.free_formula H v,hh]; rfl
  have hs (X) (_hx : IsPoly P.L 1 X) := (T.regular_marked X).fixed.smooth 0
  rw [rep_eq] at hf ht
  have h₁ : large A 0 1 P.κ F ≤ ENNReal.ofReal C * large A 0 0 P.κ v.val := by
    unfold large
    rw [ho,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hs]
    exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 10) _).trans hf
  have h₂ : star A 0 1 F ≤ ENNReal.ofReal C * (star A 0 0 v.val +
      ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * large A 0 0 P.κ v.val) := by
    unfold Volume.star
    rw [ho,relabelRemainder_globalZeroNorm P.odd.pos _ _ hs]
    exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 10) _).trans ht
  have ha : ENNReal.ofReal C ≤ a := ENNReal.ofReal_le_ofReal (by linarith)
  have hh := h₁.trans (mul_le_mul_of_nonneg_right ha zero_le)
  rw [Anchored.size_eq,combined_eq]
  refine ⟨hh,max_le (h₂.trans ?_) ?_⟩
  · unfold a
    rw [mul_comm (2:ℝ),ENNReal.ofReal_mul hC.le,ENNReal.ofReal_ofNat,mul_assoc,
      two_mul (mixed A 0 P.κ v.val)]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _)
      ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hm.2) zero_le).trans
        (le_max_right _ _))) zero_le
  · refine (mul_le_mul_of_nonneg_left hh zero_le).trans ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le

include H hm hC hstep hu hb in
theorem restored (v : A.V y) (hd : d = 0 ∨ BlockGap B₀ {parentMark P.L y} d) :
    let G := contact A g m (k+1) B₀ (E.free v).val
    let a := ENNReal.ofReal (fillPrice P B₀ * (2*C) * (2:ℝ)^(-d/2))
    AtMark A 0 (B₀ ∪ {parentMark P.L y}) G ∧
      large A 0 0 P.κ G ≤ a * ENNReal.ofReal (Anchored.size v) ∧
      mixed A 0 P.κ G ≤ a * ENNReal.ofReal (A.combined v) := by
  intro G a
  have h := contact_cost H hb (y := parentMark P.L y) rfl hm.1.1 hu (k+1) (E.free v)
    (by norm_num : (-1:ℝ) ≤ 0) le_rfl hd
  rw [zero_add] at h
  obtain ⟨hf,ht⟩ := free_spare H hm hC hstep E v
  have hp := fill_pos P B₀
  have heq : a = ENNReal.ofReal (fillPrice P B₀ * (2:ℝ)^(-d/2)) * ENNReal.ofReal (2*C) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; unfold a; congr 1; ring
  rw [heq,mul_assoc,mul_assoc _ (ENNReal.ofReal (2*C))]
  refine ⟨contact_support H hb hm.1.1 _ _,h.1.trans (mul_le_mul_of_nonneg_left hf zero_le),
    max_le (h.2.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ht) zero_le)) ?_⟩
  refine (mul_le_mul_of_nonneg_left h.1 zero_le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) zero_le

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
