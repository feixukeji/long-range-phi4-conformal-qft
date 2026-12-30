import ConformalQFT.BridgeGainProjection

/-! The restored weight costs at most two per occupied site. For a
single site its value at zero leaves only a small Wick correction. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Supported At JetBd h_pos)
open Mesh.Quotient.Gain (avg coeff coeff_norm parents central subset_children collapse
  pay pay_nn pay_single pay_gap)
open private Mesh.Quotient.Gain.factor from ConformalQFT.TwistGainEstimate
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] Bridge.siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
  (h : A.S.rg.size y ≤ 1) {a : ℕ} [NeZero a] {γ : Measure Sm} {w : ℝ} {u : Sm → ℂ}
include h

lemma residual_zero (he : P.coeff * ε ≤ 1/2048) {Y : Finset (Volume.Site a)} (hy : Y.card = 1)
    (hu : JetBd A.S.rg.h (4*P.κ) Y (avg γ u) (w*2^Y.card)) :
    ‖residual A J y γ Y u 0‖ ≤ w/512 := by
  have hh := at_zero hu (h_pos A).le
  rw [hy,pow_one] at hh
  rw [residual,coeff,if_pos (by omega),← mul_one (avg γ u 0),mul_assoc,one_mul,
    ← mul_sub,norm_mul]
  exact (mul_le_mul hh (tilde_zero A J y h he hy) (norm_nonneg _)
    ((norm_nonneg _).trans hh)).trans_eq (by ring)

lemma residual_jet (he : P.A*ε ≤ 1) {Y : Finset (Volume.Site a)} (hy : 0 < Y.card) (hw : 0 ≤ w)
    (hu : JetBd A.S.rg.h (4*P.κ) Y (avg γ u) (w*2^Y.card)) :
    JetBd A.S.rg.h (4*P.κ) Y (residual A J y γ Y u) (8^Y.card*w) := by
  have ht := (coeff_norm Y γ u).trans (at_zero hu (h_pos A).le)
  exact (hu.sub ((tilde_jet A J y h he Y).smul (coeff γ Y u))).mono
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))).trans
      (Mesh.Quotient.Gain.factor hy hw))

variable [NeZero P.L] {W : Activities (a*P.L)} {Y : Finset (Volume.Site (a*P.L))}

theorem piece_bound (he : P.A*ε ≤ 1) (he' : P.coeff * ε ≤ 1/2048)
    (hgap : 8*(16:ℝ)^9 ≤ (P.L:ℝ)^5) (hc : 4*(P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2)
    (hr : (P.L:ℝ)^(-scalingDimension ε) ≤ 1)
    (ht : (P.L:ℝ)^(-scalingDimension ε)*(5 + fee P.κp / P.c) ≤ 1/256)
    (hs : Supported W) (ha : At 0 W) (hw : 0 ≤ w)
    (hu : JetBd A.S.rg.h (4*P.κ) Y (avg γ (W Y)) (w*2^Y.card)) :
    JetBd A.S.rg.h P.κ (parents a P.L Y) (piece A J y γ W Y)
      (pay P.L Y.card (parents a P.L Y).card w) := by
  by_cases hz : W Y = 0
  · rw [piece_zero A J y hz]
    exact (JetBd.zero _ _ _).mono (pay_nn _ _ _ hw)
  have hconn : Cluster.Conn Volume.Adj Y := by_contra fun h => hz (hs Y h)
  have h0 : 0 ∈ Y := by_contra fun h => hz (ha Y h)
  have hn := card_pos.mpr hconn.1
  have hj := residual_jet A J y h he hn hw hu
  by_cases h1 : Y.card = 1
  · have hx := central P.L180 hconn h0 (by omega)
    have hpay : pay P.L Y.card (parents a P.L Y).card w = w/8 := by
      rw [h1,hx,card_singleton,pay_single P.odd.pos]
    rw [hpay]
    exact single A J y h he hc hr (subset_children Y) hw hj ht hx h1
      (residual_zero A J y h he' h1 hu)
  exact (ordinary A J y h he hc hr (subset_children Y) hw hj card_image_le).mono
    (pay_gap P.odd.pos hgap hn (collapse P.L180 hconn h0 h1) hw)

end
end ConformalQFT.Lattice.Bridge.Gain
