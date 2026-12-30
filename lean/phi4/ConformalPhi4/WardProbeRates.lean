import ConformalPhi4.WardProbeCalibration

/-! The rates and numerical separation conditions for both
calibrated probes, without any further smallness condition. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)
variable (lin : LinearRead A g m) (law : ProbeLaw A g m)
  {a : ℝ} (p : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ))
  (samples : F.Samples r f p.test.compact a (chartPrice D U C f))
  (gaps : Gaps P C B ε)
local notation "O" => A.Center (-1)
local notation "E" => A.Center 1
local notation "Z₁" => ℝ × O
local notation "Z₂" => ℝ × ℝ × E
local notation "Y₁" => O × Z₁
local notation "Y₂" => E × Z₂

lemma rates (P : Plan N) (ε : ℝ) :
    Wick.rate P.L ε .linear = Abstract.shell P.L (scalingDimension ε) ∧
    Wick.rate P.L ε .square = (P.L:ℝ)^(-2*scalingDimension ε) ∧
    Wick.rate P.L ε .fourth = (P.L:ℝ)^(-4*scalingDimension ε) := by
  simp only [rate_eq,Wick.Power.degree,Abstract.shell]
  norm_num

lemma mass_rates (A : D.Dynamics P ε) :
    evenRem P ≤ (1-ε)/(P.L:ℝ)^3 ∧
    (1-ε)/(P.L:ℝ)^3 < (P.L:ℝ)^(-2*scalingDimension ε)/2 ∧
    ((P.L:ℝ)^(3-scalingDimension ε))⁻¹ < Abstract.shell P.L (scalingDimension ε)/2 := by
  have hp := zero_lt_one.trans P.L1
  have hs := A.S.small.range
  have h : 2 < (P.L:ℝ)^(3 - 2*scalingDimension ε) :=
    (show 2 < (P.L:ℝ) by linarith [P.large]).trans_le
      ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le P.L1.le
        (by unfold scalingDimension; linarith [hs.1])))
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),evenRem,← Real.rpow_natCast,← Real.rpow_add hp]
    have he := (Real.rpow_le_rpow_of_exponent_le P.L1.le
      (show -(7/2:ℝ)+2*Abstract.η+(↑(3:ℕ):ℝ) ≤ -(1/4) by norm_num [Abstract.η])).trans
        (rpow_quarter P.large)
    exact he.trans (by linarith [hs.2])
  · rw [div_lt_iff₀ (by positivity),div_mul_eq_mul_div,lt_div_iff₀ (by norm_num : (0:ℝ)<2),
      ← Real.rpow_natCast,← Real.rpow_add hp]
    rw [show -2*scalingDimension ε+(↑(3:ℕ):ℝ) = 3-2*scalingDimension ε by norm_num; ring]
    linarith [hs.1]
  rw [inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2),
    Abstract.shell,← Real.rpow_add hp,one_mul]
  rwa [show -scalingDimension ε+(3-scalingDimension ε) = 3 - 2*scalingDimension ε by ring]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
