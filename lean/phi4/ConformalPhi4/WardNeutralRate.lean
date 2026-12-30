import ConformalPhi4.WardNeutralSize

/-! Extra margin to use a transported unit for the scalar projection.
The multiplier only involves data chosen before the block size. -/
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
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

def inflation (P : Plan N) := 5000 * (1 + scalarPrice P)

lemma inflation_big (P : Plan N) : 5000 ≤ inflation P := by
  unfold inflation; linarith [scalarPrice_pos P]

def margin (P : Plan N) : Prop :=
  inflation P * (2 * Volume.projectionPrice P.G P.K₀) < (P.L:ℝ)^Abstract.η

def Room (P : Plan N) (B ε : ℝ) : Prop :=
  inflation P * restRate P B ε (scalingDimension ε) ≤ Abstract.rate P.L (scalingDimension ε) ∧
  inflation P * restRate P B ε (2*scalingDimension ε) ≤
    Abstract.rate P.L (scalingDimension ε) * Abstract.shell P.L (scalingDimension ε)

theorem room_eventually (hm : margin P) (B : ℝ) : ∀ᶠ ε in 𝓝[>] 0, Room P B ε := by
  have hL := zero_lt_one.trans P.L1
  have h (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      inflation P * restRate P B ε (a*scalingDimension ε) ≤ (P.L:ℝ)^(-(a*scalingDimension ε)+Abstract.η) := by
    have hf : Continuous (fun ε => inflation P * restRate P B ε (a*scalingDimension ε)) := by
      unfold restRate constantRate scalingDimension
      fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
    have hg : Continuous (fun ε => (P.L:ℝ)^(-(a*scalingDimension ε)+Abstract.η)) := by
      unfold scalingDimension
      fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
    have hs : inflation P * restRate P B 0 (a*scalingDimension 0) <
        (P.L:ℝ)^(-(a*scalingDimension 0)+Abstract.η) := by
      rw [restRate,constantRate,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,add_zero,
        ← mul_assoc,← mul_assoc,Real.rpow_add hL,mul_comm ((P.L:ℝ)^(-(a*scalingDimension 0)))]
      rw [mul_assoc (inflation P) 2 (Volume.projectionPrice P.G P.K₀)]
      exact mul_lt_mul_of_pos_right hm (by positivity)
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hf.tendsto 0).eventually_lt (hg.tendsto 0) hs).mono (fun _ h => h.le))
  filter_upwards [h 1,h 2] with ε h₁ h₂
  rw [one_mul] at h₁
  refine ⟨h₁,?_⟩
  unfold Abstract.rate Abstract.shell
  rw [← Real.rpow_add hL,show -scalingDimension ε+Abstract.η + -scalingDimension ε =
    -(2*scalingDimension ε)+Abstract.η by ring]
  exact h₂

lemma rate_lt (A : D.Dynamics P ε) : Abstract.rate P.L (scalingDimension ε) < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg P.L1
  unfold Abstract.η scalingDimension
  linarith [A.S.small.range.2]

lemma Room.cap (h : Room P B ε) (A : D.Dynamics P ε) :
    restRate P B ε (scalingDimension ε) ≤ 1/5000 := by
  by_cases hn : restRate P B ε (scalingDimension ε) ≤ 0
  · exact hn.trans (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right (inflation_big P) (le_of_not_ge hn)
  linarith only [h₁,h.1,rate_lt A]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
