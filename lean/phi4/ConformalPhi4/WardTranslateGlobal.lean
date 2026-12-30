import ConformalPhi4.WardWickColumn
import ConformalPhi4.WardTranslateLocal

/-! Translation in the global weighted zero-field norm. The small
coefficient in front of the large-field contribution is retained. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}
open Volume FSp Tiling Finset EndPoint
open scoped ENNReal
variable {x : R3} {X Y : Finset Blk} {u : Data A} {p : ℝ}
    (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
    (hu : AtMark A 0 Y u) (h₁ : Volume.large A 0 0 P.κ u ≠ ⊤)
    (h₂ : Volume.star A 0 0 u ≠ ⊤)

include hf hr hu h₁ h₂ in
theorem translate_star (n : ℕ) (p : ℝ) :
    Volume.star A 0 p (translate A (offset A n f) u) ≤
      ENNReal.ofReal (jetPrice D P M) * (Volume.star A 0 p u +
        ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ M r) *
          Volume.large A 0 p P.κ u) := by
  let a := ENNReal.ofReal (jetPrice D P M)
  let b := ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ M r)
  let F := fun X => fieldNorm A.S.rg.h P.κ (u X)
  let Z := fun X => zeroFieldNorm A.S.rg.t (u X)
  change _ ≤ a * (polymerNorm P.L 0 p Z + b * polymerNorm P.L 0 p F)
  rw [← polymerNorm_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (polymerNorm_add_le _ _ _ _ _) zero_le)
  rw [← polymerNorm_mul]
  exact polymerNorm_mono_poly fun _ hX => translate_local hf hr hu h₁ h₂ n hX

def translatedPrice (D : DCutoff) (U : PairPlan P) (M : ℝ) (r : ℕ) :=
  U.src.K₂ * (jetPrice D P M *
    (1 + P.starCost * shiftCost D P.κ M r) + P.starCost * shiftCost D P.κ M r)

include hf hr hu h₁ h₂ in
theorem translated_charge (U : PairPlan P) (n : ℕ) {k : Family A}
    (he : values k = translate A (offset A n f) u) :
    U.charge A k ≤ ENNReal.ofReal (translatedPrice D U M r) * mixed A 0 P.κ u := by
  let W := mixed A 0 P.κ u
  let b := shiftCost D P.κ M r
  let a := jetPrice D P M
  have hp : 0 < b := Real.exp_pos _
  have hq : 0 < a := jetPrice_pos P D hf.2.1
  have hps := starCost_nn P
  have hε := A.S.small.range.1
  have hε₁ := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hsmall : ε^(9/4:ℝ) ≤ ε^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hbase : ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * b) * Volume.large A 0 0 P.κ u ≤
      ENNReal.ofReal (P.starCost*b) * W := by
    rw [mul_right_comm P.starCost,ENNReal.ofReal_mul (mul_nonneg hps hp.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal hsmall) zero_le).trans (le_max_right _ _)) zero_le
  have hlarge := move_large 0 hu (fun _ hx => TestAt.regulator A n hf hr hx)
  have hfield : ENNReal.ofReal ((A.S.rg.t / A.S.rg.h)^9) *
      Volume.large A 0 0 (2*P.κ) (values k) ≤ ENNReal.ofReal (P.starCost*b) * W := by
    rw [he]
    refine (mul_le_mul (ENNReal.ofReal_le_ofReal A.S.ratio) hlarge zero_le zero_le).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    exact hbase
  have hstar : Volume.star A 0 0 (values k) ≤
      ENNReal.ofReal (a*(1+P.starCost*b)) * W := by
    rw [he,ENNReal.ofReal_mul hq.le,ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one,mul_assoc,add_mul,one_mul]
    exact (translate_star hf hr hu h₁ h₂ n 0).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) hbase) zero_le)
  change _ ≤ ENNReal.ofReal (U.src.K₂ * (a * (1 + P.starCost * b) + P.starCost * b)) * W
  unfold PairPlan.charge
  rw [ENNReal.ofReal_mul U.src.kp.le,ENNReal.ofReal_add (by positivity) (by positivity),
    mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hstar hfield) zero_le

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
