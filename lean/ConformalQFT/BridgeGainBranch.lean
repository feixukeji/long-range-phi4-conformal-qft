import ConformalQFT.BridgeGainAbsorb

/-! A singleton uses the radial gain and the small value at the origin.
For a larger polymer the cardinality weight will pay the full cost. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (reg along Direction JetBd children down h_pos)
open Mesh.Quotient.Gain (reg_one size_nn reg_half)
open private Mesh.Quotient.Gain.small_arithmetic from ConformalQFT.TwistGainBranch
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local instance high] Bridge.siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*P.L))} {w : ℝ} {u : Sm → ℂ}

def branch (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*P.L)))
    (u : Sm → ℂ) (φ : Sm) := u (down P.L ε φ) * freePart A J y X Y φ

lemma branch_line (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*P.L)))
    (u : Sm → ℂ) (φ f : Sm) :
    along (branch A J y X Y u) φ f = fun t =>
      along u (down P.L ε φ) (down P.L ε f) t * along (freePart A J y X Y) φ f t :=
  funext fun t => by simp only [along,branch,Volume.down_line]

variable (h : A.S.rg.size y ≤ 1) (he : P.A * ε ≤ 1)
    (hc : 4*(P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2)
    (hr : (P.L:ℝ)^(-scalingDimension ε) ≤ 1)
    (hy : Y ⊆ children P.L X) (hw : 0 ≤ w) (hu : JetBd A.S.rg.h (4*P.κ) Y u (8^Y.card*w))
include h he hc hr hy hw hu

lemma single (ht : (P.L:ℝ)^(-scalingDimension ε)*(5 + fee P.κp / P.c) ≤ 1/256)
    (hX : X = {0}) (hY : Y.card = 1) (hzero : ‖u 0‖ ≤ w/512) :
    JetBd A.S.rg.h P.κ X (branch A J y X Y u) (w/8) := by
  intro φ hp f hf
  have df := downward P.odd hf hy ε
  have dp := downward P.odd (dir_size X hp) hy ε
  have hrp : 0 < (P.L:ℝ)^(-scalingDimension ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast P.odd.pos) _
  rw [hY,pow_one] at hu
  obtain ⟨hs,hJ⟩ := directional (h_pos A) (by linarith [P.κp]) (by positivity) hu
    hrp hr (size_nn ..) dp df
  obtain ⟨hd,hF⟩ := free_jet A J y h he hy hp hf
  rw [hX,card_singleton,pow_one] at hF
  rw [← hX] at hF
  rw [branch_line]
  refine ⟨hs.mul hd,(Jn_mul_le hs hd 0).trans ((mul_le_mul hJ hF (Jn_nonneg ..)
    ((Jn_nonneg ..).trans hJ)).trans ?_)⟩
  rw [← reg_half P.κ X φ]
  exact Mesh.Quotient.Gain.small_arithmetic hrp hw
    (Real.exp_pos _) (damp_le A φ) (reg_one (half_pos P.κp).le _ _)
    (Volume.reg_pos ..).le (reg_down P.odd P.κp hc hp hy)
    (absorb A he hy hX hY φ) ht hzero

lemma ordinary (hcard : X.card ≤ Y.card) :
    JetBd A.S.rg.h P.κ X (branch A J y X Y u) (16^Y.card*w) := by
  intro φ hp f hf
  have df := downward P.odd hf hy ε
  have dp := downward P.odd (dir_size X hp) hy ε
  obtain ⟨hs,hJ⟩ := hu _ dp.1 (down P.L ε f)
    ⟨df.1,fun z hz => (df.2 z hz).trans (mul_le_of_le_one_left (h_pos A).le hr)⟩
  obtain ⟨hd,hf'⟩ := free_jet A J y h he hy hp hf
  have hF := hf'.trans ((mul_le_of_le_one_right (by positivity)
    (damp_le A φ)).trans (pow_le_pow_right₀ one_le_two hcard))
  rw [branch_line]
  have hR := (reg_down P.odd P.κp hc hp hy).trans
    (Mesh.Quotient.reg_enlarge (show P.κ/2 ≤ P.κ by linarith [P.κp]) _ _)
  refine ⟨hs.mul hd,(Jn_mul_le hs hd 0).trans ((mul_le_mul
    (hJ.trans (mul_le_mul_of_nonneg_left hR (by positivity))) hF
    (Jn_nonneg ..) (mul_nonneg (by positivity) (Volume.reg_pos ..).le)).trans_eq ?_)⟩
  rw [show (16:ℝ) = 8*2 by norm_num,mul_pow]
  ring

end
end ConformalQFT.Lattice.Bridge.Gain
