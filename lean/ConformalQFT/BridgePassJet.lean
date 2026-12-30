import ConformalQFT.BridgePassInput
import ConformalQFT.PatchRead

/-! For a fixed shell B6 bounds the averaged jet of the difference
of two remainders. Polarization then gives all six extraction probes. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (Patch restrict)
open private Mesh.coeff_limit from ConformalQFT.PatchRead
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) {X : Finset Blk}

def mean (R : A.S.rg.Rem) (X : Finset Blk) := averagedR J.M.P (restrict X) (R.val X)

lemma mean_bound (R : A.S.rg.Rem) (hx : IsPoly P.L 0 X) :
    (∀ φ : Patch X, Integrable (fun ζ => R.val X (restrict X ζ + φ)) J.M.P) ∧
    ContDiff ℝ 9 (mean A J R X) ∧
    zeroFieldNorm A.S.rg.t (mean A J R X) ≤ ENNReal.ofReal (Limit.jetPrice A X * ‖R‖) := by
  obtain ⟨U,hU⟩ := (A.S.rg.rem_class R).regular X hx
  obtain ⟨hf,hz⟩ := Limit.rem_norm A R hx
  rw [← hU] at hf hz
  let a := (A.S.rg.t/A.S.rg.h)^9
  have ht : 0 ≤ A.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh := Limit.h_positive A
  have ha : 0 ≤ a := by unfold a; positivity
  have hu := add_le_add hz (mul_le_mul_of_nonneg_left hf (zero_le (a := ENNReal.ofReal a)))
  have hb := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hu
  obtain ⟨hi,hc,_,h⟩ := (End.estimate A J).taylorFluctuation 0 X hx U hb
  unfold mean averagedR
  rw [← hU]
  refine ⟨hi,hc,h.trans ?_⟩
  have hk := P.kp
  have he : Limit.jetPrice A X * ‖R‖ = P.K₀ * 2^X.card * (‖R‖ + a * (‖R‖/ε^2)) := by
    unfold Limit.jetPrice a; ring
  rw [he,ENNReal.ofReal_mul (show 0 ≤ P.K₀ * 2^X.card by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_left hu zero_le

lemma mean_sub (R S : A.S.rg.Rem) (hx : IsPoly P.L 0 X) :
    mean A J (R-S) X = mean A J R X - mean A J S X := by
  funext φ
  exact integral_sub ((mean_bound A J R hx).1 φ) ((mean_bound A J S hx).1 φ)

lemma of_bound {E : Type} [NormedAddCommGroup E] (u : ℕ → E) (v : E)
    {b : ℕ → ℝ} (h : Tendsto b atTop (𝓝 0)) (hb : ∀ n, ‖u n-v‖ ≤ b n) :
    Tendsto u atTop (𝓝 v) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb h)

variable {y : ℕ → A.S.rg.Point} {z : A.S.rg.Point}
    (hy : Tendsto (fun n => A.S.rg.size (y n-z)) atTop (𝓝 0))
include hy

lemma mean_jet (hx : IsPoly P.L 0 X) {d : ℕ} (hd : d ≤ 9) :
    Tendsto (fun n => iteratedFDeriv ℝ d (mean A J (y n).2.2.1 X) 0) atTop
      (𝓝 (iteratedFDeriv ℝ d (mean A J z.2.2.1 X) 0)) := by
  obtain ⟨C,hC,hc⟩ := A.trace_bound hx.2
  have ht : 0 < A.S.rg.t := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  have hj : 0 ≤ Limit.jetPrice A X := by
    have := Limit.h_positive A
    have := P.kp
    unfold Limit.jetPrice; positivity
  have h := (((rem_limit A.S.rg hy).const_mul (Limit.jetPrice A X)).const_mul
    (A.S.rg.t^d/d.factorial)⁻¹).const_mul ((C+1)^d)
  simp only [mul_zero] at h
  refine of_bound (fun n => iteratedFDeriv ℝ d (mean A J (y n).2.2.1 X) 0)
    (iteratedFDeriv ℝ d (mean A J z.2.2.1 X) 0) h (fun n => ?_)
  let R := (y n).2.2.1
  let S := z.2.2.1
  have hh (v) := ((mean_bound A J v hx).2.1.of_le
    (by exact_mod_cast hd : (d : WithTop ℕ∞) ≤ 9)).contDiffAt (x := 0)
  have hb := Limit.op_bound (show 0 < C+1 by positivity) (fun v => (hc v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
    ht (mul_nonneg hj (norm_nonneg (R-S))) (mean_bound A J (R-S) hx).2.2 hd
  rw [mean_sub A J R S hx] at hb
  rw [← iteratedFDeriv_sub_apply (i := d) (hh (y n).2.2.1) (hh z.2.2.1)]
  exact hb

lemma line_limit (hx : IsPoly P.L 0 X) {d : ℕ} (hd : d ≤ 9) (φ : Patch X) :
    Tendsto (fun n => iteratedDeriv d (fun t : ℝ => mean A J (y n).2.2.1 X (t • φ)) 0) atTop
      (𝓝 (iteratedDeriv d (fun t : ℝ => mean A J z.2.2.1 X (t • φ)) 0)) := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => (Patch X : Type)) ℂ
    (fun _ => φ)).continuous
  rw [← Projection.diag_line (mean_bound A J z.2.2.1 hx).2.1 hd]
  exact ((h.tendsto _).comp (mean_jet A J hy hx hd)).congr fun n =>
    Projection.diag_line (mean_bound A J _ hx).2.1 hd φ

lemma coef_limit (hx : IsPoly P.L 0 X) (j : Fin 6) :
    Tendsto (fun n => stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input (y n)) X j) atTop
      (𝓝 (stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input z) X j)) := by
  let u := restrict X (cst 1)
  let v := fun i => restrict X (crdF i (bar X i))
  let H (w : A.S.rg.Point) d (φ : Patch X) :=
    iteratedDeriv d (fun t : ℝ => mean A J w.2.2.1 X (t • φ)) 0
  let mix (w : A.S.rg.Point) (i : Fin 3) := (H w 2 (u+v i) - H w 2 u - H w 2 (v i))/2
  have h₂ := line_limit A J hy hx (d := 2) (by decide)
  obtain ⟨hg,hm⟩ := couplings A.S.rg hy
  exact Mesh.coeff_limit (a := fun n => mix (y n)) (a' := mix z) hg hm
    (tendsto_const_nhds (x := (P.L:ℝ)^(-(3-ε)/2) * J.D.cov.Cp 0))
    (line_limit A J hy hx (d := 0) (by decide) u) (h₂ u)
    (line_limit A J hy hx (d := 4) (by decide) u)
    (fun i => (((h₂ (u+v i)).sub (h₂ u)).sub (h₂ (v i))).div_const 2) X.card j

end
end ConformalQFT.Lattice.Bridge.Pass
