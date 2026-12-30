import ConformalQFT.BridgeGainUncovered

/-! One removed child leaves at least half of the central block.
The absolute field is paid for by the remaining quartic integral. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (reg rep children upper)
open Mesh.Quotient.Gain (reg_patch reg_one size patch blocks below all_children)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
attribute [local instance high] Bridge.siteEq

def fee {κ : ℝ} (hk : 0 < κ) :=
  (BMS.pointwise_field_bound 1 6 (by decide) (κ/2) (1/4) (half_pos hk) (by norm_num)).choose

lemma fee_pos {κ : ℝ} (hk : 0 < κ) : 0 < fee hk :=
  (BMS.pointwise_field_bound 1 6 (by decide) (κ/2) (1/4) (half_pos hk)
    (by norm_num)).choose_spec.1

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) {a : ℕ} [NeZero a] [NeZero P.L]
  {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*P.L))}

lemma absorb (he : P.A * ε ≤ 1) (hy : Y ⊆ children P.L X)
    (hX : X = {0}) (hY : Y.card = 1) (φ : Sm) :
    (5 + size X φ / A.S.rg.h) * damp A X Y φ ≤
      (5 + fee P.κp / P.c) * reg (P.κ/2) X φ := by
  have hz : blocks X = {upper rep (0 : Volume.Site a)} := by rw [blocks,hX,image_singleton]
  have hZ : IsPoly P.L 1 (blocks X) := by
    rw [hz]
    exact BMS.Order.Interpolation.Quad.singleton_poly P.L _
  have hc : (blocks X).card ≤ 8 := by rw [hz,card_singleton]; decide
  have h8 : (below P.L Y).card ≤ 8 := card_image_le.trans (by omega)
  have hs : scaledRegion P.L (below P.L Y) ⊆ blockRegion (blocks X) := by
    have hl : ∀ z ∈ blocks X, z.lev = 0+1 := Volume.upper_level rep X
    have hu : below P.L Y ⊆ kids P.L (blocks X) := by
      rw [← all_children P.odd]
      exact image_mono _ hy
    rw [← scaled_kids P.odd hl]
    exact Set.iUnion₂_mono' fun z h => ⟨z,hu h,Set.Subset.refl _⟩
  have hv := scaled_volume_ge ((by decide : 4 ≤ 180).trans P.L180) hZ.1.1 h8
  let x := D.center P.L ε
  let Q := quarticOn (remaining X Y) (patch X φ)
  have hx : 0 < x := A.S.pos
  have h := (BMS.pointwise_field_bound 1 6 (by decide) (P.κ/2) (1/4) (half_pos P.κp)
    (by norm_num)).choose_spec.2 P.odd.pos hZ hc _ (scaled_meas P.odd.pos _) hs hv
      x hx (A.S.range.2.trans he) (patch X φ) 1 le_rfl
  change size X φ ^ 1 ≤ fee P.κp * x^(-((1:ℕ):ℝ)/4) *
    Real.exp (1/4*x*Q) * largeReg (P.κ/2) (patch X φ) at h
  rw [pow_one,Nat.cast_one,neg_div,reg_patch] at h
  have ht : size X φ / A.S.rg.h * damp A X Y φ ≤ fee P.κp / P.c * reg (P.κ/2) X φ := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (Volume.h_pos A).le)
      (show 0 ≤ damp A X Y φ from (Real.exp_pos _).le)).trans_eq ?_
    have hcp := P.cp
    have hu : Real.exp (1/4*x*Q) * damp A X Y φ = 1 := by
      change Real.exp (1/4*x*Q) * Real.exp (-(x/4)*Q) = 1
      rw [← Real.exp_add,show 1/4*x*Q + -(x/4)*Q = 0 by ring,Real.exp_zero]
    rw [show A.S.rg.h = P.c * x^(-(1/4):ℝ) from rfl]
    rw [show 1/4*x*Q = x*Q/4 by ring] at hu
    field_simp
    linear_combination fee P.κp * reg (P.κ/2) X φ * hu
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((damp_le A φ).trans
    (reg_one (half_pos P.κp).le X φ)) (by norm_num)) ht

end
end ConformalQFT.Lattice.Bridge.Gain
