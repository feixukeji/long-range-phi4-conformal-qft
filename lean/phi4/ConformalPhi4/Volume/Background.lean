import ConformalPhi4.Volume.MarkInput
import ConformalPhi4.BMSOrbitStep

/-! The constant corner of the two-mark calculation is the actual autonomous
B12 output. This identity holds on the full Sobolev field space. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε}

set_option maxHeartbeats 1000000 in
theorem corner_zero (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (k k' : Data A) :
    corner A g m n j k k' 0 0 =
      concreteK P.L P.odd (scalingDimension ε) A.J.D.cov A.J.M.P id (A.input g m n) := by
  have hd : 3-4*scalingDimension ε = ε := by unfold scalingDimension; ring
  have hc : -(3-ε)/2 = -(2*scalingDimension ε) := by unfold scalingDimension; ring
  have hcoef : stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g m n) =
      fun X => extractR A.J.M.P (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)
        ((A.input g m n).R X) (A.input g m n).g (A.input g m n).m
        ((P.L:ℝ)^(-(2*scalingDimension ε)) * A.J.D.cov.Cp 0) := by
    funext X
    rw [stepRCoef,hc]
  funext Z φ
  simp only [corner,concreteK,stepF₀,stepF₁,hcoef,ctAt,hd,id_eq,zero_mul,add_zero]

theorem bare_input (A : D.Dynamics P ε) (g m : ℝ) :
    A.bulkInput g m 0 = 0 := by
  funext X φ
  unfold Dynamics.bulkInput Dynamics.input
  rw [Dynamics.Critical.initial,stepInputK_initial]; rfl

lemma relabel_input {σ L : ℕ} {hσ : 2 ≤ σ} (hL : 1 ≤ L)
    (C : E3 → ℝ) (u : StepInput σ hσ) :
    stepInputK L 0 C {u with R := relabelRemainder L 0 1 u.R} =
      relabelRemainder L 0 1 (stepInputK L 1 C u) := by
  funext X φ
  by_cases hx : IsPoly L 0 X
  · simp only [stepInputK,relabelRemainder,dif_pos hx,layer_localQ hL hx,layer_potential hx.2]
  · exact (stepInputK_supported C (u := {u with R := relabelRemainder L 0 1 u.R})
      (relabelRemainder_supported _) X hx φ).trans (relabelRemainder_supported _ X hx φ).symm

theorem background_update (h : A.Critical g m) (n : ℕ) (j : E3 → ℝ) (k k' : Data A) :
    A.bulkInput g m (n+1) =
      relabelRemainder P.L 0 1 (corner A g m n j k k' 0 0) := by
  rw [corner_zero]
  unfold Dynamics.bulkInput Dynamics.input
  rw [h.step,relabel_input P.odd.pos,← A.next]
  apply congrArg (relabelRemainder P.L 0 1)
  funext X φ
  exact step_add_back P.L P.odd (scalingDimension ε) A.J.D.cov A.J.M.P A.J.v
    (A.input g m n) X φ

end
end ConformalPhi4.Volume
