import ConformalPhi4.WardConstantRest

/-! Centered scalar projection with the common rates r and r s. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} (hv : RealData v.val)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)
open Abstract Filter Topology

def SmallScalar (P : Plan N) (B ε : ℝ) : Prop :=
  restRate P B ε (scalingDimension ε) ≤ Abstract.rate P.L (scalingDimension ε) ∧
  restRate P B ε (2*scalingDimension ε) ≤
    Abstract.rate P.L (scalingDimension ε) * Abstract.shell P.L (scalingDimension ε)

def LargeScalar (P : Plan N) : Prop :=
  2 * Volume.projectionPrice P.G P.K₀ < (P.L:ℝ)^η

theorem scalar_eventually (hp : LargeScalar P) (B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), SmallScalar P B ε := by
  have hL := zero_lt_one.trans P.L1
  have h (a : ℝ) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), restRate P B ε (a*scalingDimension ε) ≤
        (P.L:ℝ)^(-(a*scalingDimension ε)+η) := by
    have hf : Continuous (fun ε => restRate P B ε (a*scalingDimension ε)) := by
      unfold restRate constantRate scalingDimension
      fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
    have hg : Continuous (fun ε => (P.L:ℝ)^(-(a*scalingDimension ε)+η)) := by
      unfold scalingDimension
      fun_prop (disch := first | positivity | exact hL.ne')
    have hs : restRate P B 0 (a*scalingDimension 0) <
        (P.L:ℝ)^(-(a*scalingDimension 0)+η) := by
      rw [restRate,constantRate,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,add_zero,
        ← mul_assoc,Real.rpow_add hL,mul_comm ((P.L:ℝ)^(-(a*scalingDimension 0)))]
      exact mul_lt_mul_of_pos_right hp (by positivity)
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hf.tendsto 0).eventually_lt (hg.tendsto 0) hs).mono (fun _ h => h.le))
  filter_upwards [h 1,h 2] with ε h₁ h₂
  rw [one_mul] at h₁
  refine ⟨h₁,?_⟩
  unfold Abstract.rate Abstract.shell
  rw [← Real.rpow_add hL,show -scalingDimension ε+η + -scalingDimension ε =
    -(2*scalingDimension ε)+η by ring]
  exact h₂

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
