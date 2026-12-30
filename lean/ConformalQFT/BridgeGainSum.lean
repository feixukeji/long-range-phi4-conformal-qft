import ConformalQFT.BridgeGainEstimate

/-! Sum over the fibres of the parent map. Each fine set charges one
coarse set, including when the mass bound is zero. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Supported At JetBd h_pos Pol)
open Mesh.Quotient.Gain (avg coeff_norm parents pay pay_nn fibre cost_sum)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] Bridge.siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
  {a : ℕ} [NeZero a] [NeZero P.L] {γ : Measure Sm} {b : ℝ}
  {W : Activities (a*P.L)} {w : Pol (a*P.L) ℝ}

theorem total (h : A.S.rg.size y ≤ 1) (he : P.A*ε ≤ 1) (he' : P.coeff * ε ≤ 1/2048)
    (hgap : 8*(16:ℝ)^9 ≤ (P.L:ℝ)^5) (hc : 4*(P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2)
    (hr : (P.L:ℝ)^(-scalingDimension ε) ≤ 1)
    (ht : (P.L:ℝ)^(-scalingDimension ε)*(5 + fee P.κp / P.c) ≤ 1/256)
    (hw : Supported W) (h0 : At 0 W) (hn : ∀ Y, 0 ≤ w Y)
    (hb : (∑ Y, ((P.L:ℝ)^5)^Y.card*w Y) ≤ b)
    (hu : ∀ Y, JetBd A.S.rg.h (4*P.κ) Y (avg γ (W Y)) (w Y * 2^Y.card)) :
    ‖projectValue (P := P) (a := a) γ W‖ ≤ b ∧
      Mass A P.κ (principal A J y γ W - projectValue (P := P) (a := a) γ W •
        principalUnit A J y a) (b/8) := by
  constructor
  · rw [project_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun Y _ => ?_).trans hb)
    have hL : (2:ℝ) ≤ P.L := by linarith [P.large]
    have h2 : (2:ℝ) ≤ (P.L:ℝ)^5 :=
      hL.trans (le_self_pow₀ (one_le_two.trans hL) (by decide))
    refine (coeff_norm Y _ _).trans ((at_zero (hu Y) (h_pos A).le).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2 _) (hn _)
  refine ⟨Mesh.Quotient.Gain.cost a P.L w,fun X => sum_nonneg fun Y _ => pay_nn _ _ _ (hn Y),
    (cost_sum w).trans_le (div_le_div_of_nonneg_right hb (by norm_num)),fun X => ?_⟩
  rw [funext (split A J y hw h0 γ X)]
  refine JetBd.sum (fibre a P.L X) (u := piece A J y γ W)
    (B := fun Y => pay P.L Y.card X.card (w Y)) fun Y hy => ?_
  have hj := piece_bound A J y h he he' hgap hc hr ht hw h0 (hn Y) (hu Y)
  have hx : parents a P.L Y = X := (mem_filter.mp hy).2
  rwa [hx] at hj

end
end ConformalQFT.Lattice.Bridge.Gain
