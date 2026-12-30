import ConformalQFT.WightmanHolomorphic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Analytic discs in the translation tube, written on a vertical
strip. One strip turns complex time back to the Wick ray. A second
strip removes the imaginary parts of the spatial coordinates. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Real
namespace ConformalQFT.Spacetime.Wick
open Complex.HadamardThreeLines
noncomputable section
set_option maxHeartbeats 1150000

abbrev OpenStrip := verticalStrip 0 1
abbrev ClosedStrip := verticalClosedStrip 0 1

def spatial (z : TubePoint) : ℝ := Real.sqrt ((z 1).im^2 + (z 2).im^2)

lemma spatial_nonneg (z : TubePoint) : 0 ≤ spatial z := Real.sqrt_nonneg _

lemma upper_iff {z : TubePoint} : z ∈ upper ↔ spatial z < (z 0).im := by
  change (0 < (z 0).im ∧ (z 1).im^2+(z 2).im^2-(z 0).im^2 < 0) ↔ _
  rw [sub_neg]
  constructor
  · exact fun h => (Real.sqrt_lt' h.1).mpr h.2
  · intro h
    have h₀ := (spatial_nonneg _).trans_lt h
    exact ⟨h₀,(Real.sqrt_lt' h₀).mp h⟩

def WickGap (z : TubePoint) := 0 < (z 0).im ∧ (z 0).re = 0 ∧ (z 1).im = 0 ∧ (z 2).im = 0

def timeArg (z : TubePoint) := (z 0 * -Complex.I).arg

def TimeReach (c : ℝ) (z : TubePoint) :=
  0 < (z 0).im ∧ |timeArg z| < c*(π/2) ∧ (z 1).im = 0 ∧ (z 2).im = 0

def Reach (c : ℝ) (z : TubePoint) :=
  0 < (z 0).im ∧ |timeArg z| < c*(π/2) ∧ spatial z < c*(z 0).im

def timePath (c : ℝ) (z : TubePoint) (w : ℂ) : TubePoint :=
  ![Complex.I * ((‖z 0 * -Complex.I‖ : ℂ) *
    Complex.exp ((timeArg z : ℂ)*Complex.I*(w/c))),z 1,z 2]

def spacePath (c : ℝ) (z : TubePoint) (w : ℂ) : TubePoint :=
  ![z 0,(z 1).re + (z 1).im*Complex.I*(w/c),(z 2).re + (z 2).im*Complex.I*(w/c)]

lemma timePath_diff (c : ℝ) (z : TubePoint) : Differentiable ℂ (timePath c z) := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> simp [timePath]
  fun_prop

lemma spacePath_diff (c : ℝ) (z : TubePoint) : Differentiable ℂ (spacePath c z) := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> simp [spacePath]

variable {c : ℝ} {z : TubePoint} {w : ℂ}

lemma timePath_end (hc : 0 < c) (z : TubePoint) : timePath c z c = z := by
  have he : Complex.I * (z 0 * -Complex.I) = z 0 := by
    rw [mul_comm, mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,mul_one]
  funext i
  fin_cases i
  · change Complex.I * ((‖z 0 * -Complex.I‖ : ℂ) * _) = z 0
    rw [div_self (Complex.ofReal_ne_zero.mpr hc.ne'),mul_one,timeArg,Complex.norm_mul_exp_arg_mul_I,he]
  · rfl
  · rfl

lemma spacePath_end (hc : 0 < c) (z : TubePoint) : spacePath c z c = z := by
  have he (a : ℂ) : (a.re:ℂ) + a.im*Complex.I*((c:ℂ)/c) = a := by
    rw [div_self (Complex.ofReal_ne_zero.mpr hc.ne'),mul_one,Complex.re_add_im]
  funext i
  fin_cases i
  · rfl
  · exact he _
  · exact he _

private lemma time_pos (hc : 0 < c) (hz : TimeReach c z) (hw : w ∈ ClosedStrip) :
    0 < (timePath c z w 0).im := by
  have hp : 0 < ‖z 0 * -Complex.I‖ := by
    apply norm_pos_iff.mpr
    exact mul_ne_zero (fun h => by have := hz.1; simp [h] at this)
      (neg_ne_zero.mpr Complex.I_ne_zero)
  let t := (timeArg z : ℂ)*Complex.I*(w/c)
  change 0 < (Complex.I * ((‖z 0 * -Complex.I‖:ℂ) * Complex.exp t)).im
  rw [Complex.I_mul_im,Complex.re_ofReal_mul,Complex.exp_re]
  refine mul_pos hp (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)))
  have he : t.im = timeArg z*w.re/c := by
    simp [t,Complex.div_ofReal_re,mul_div_assoc]
  rw [he,abs_div,abs_mul,abs_of_nonneg hw.1,abs_of_pos hc,div_lt_iff₀ hc,mul_comm (π/2)]
  exact (mul_le_of_le_one_right (abs_nonneg _) hw.2).trans_lt hz.2.1

lemma timePath_upper (hc : 0 < c) (hz : TimeReach c z) (hw : w ∈ ClosedStrip) :
    timePath c z w ∈ upper := by
  rw [upper_iff,show spatial (timePath c z w) = 0 by
    change Real.sqrt ((z 1).im^2+(z 2).im^2) = _
    simp [hz.2.2.1,hz.2.2.2]]
  exact time_pos hc hz hw

lemma timePath_start (hc : 0 < c) (hz : TimeReach c z) (hw : w.re = 0) :
    WickGap (timePath c z w) := by
  have hh : w ∈ ClosedStrip := show w.re ∈ Icc 0 1 by simp [hw]
  refine ⟨time_pos hc hz hh,?_,hz.2.2⟩
  change (Complex.I * ((‖z 0 * -Complex.I‖:ℂ) *
    Complex.exp ((timeArg z:ℂ)*Complex.I*(w/c)))).re = _
  simp [Complex.exp_im,hw]

lemma spacePath_upper (hc : 0 < c) (hz : Reach c z) (hw : w ∈ ClosedStrip) :
    spacePath c z w ∈ upper := by
  have he (a : ℂ) : ((a.re:ℂ)+a.im*Complex.I*(w/c)).im = a.im*(w.re/c) := by simp
  have hs : spatial (spacePath c z w) = spatial z * (w.re/c) := by
    unfold spatial
    change Real.sqrt ((((z 1).re:ℂ)+(z 1).im*Complex.I*(w/c)).im^2 +
      (((z 2).re:ℂ)+(z 2).im*Complex.I*(w/c)).im^2) = _
    rw [he,he,mul_pow,mul_pow,← add_mul,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (div_nonneg hw.1 hc.le)]
  rw [upper_iff,hs,mul_div_assoc',div_lt_iff₀ hc,mul_comm _ c]
  exact (mul_le_of_le_one_right (spatial_nonneg z) hw.2).trans_lt hz.2.2

lemma spacePath_start (hz : Reach c z) (hw : w.re = 0) :
    TimeReach c (spacePath c z w) := by
  refine ⟨hz.1,hz.2.1,?_,?_⟩ <;> simp [spacePath,hw]

lemma reach_upper (hc : c ≤ 1) (hz : Reach c z) : z ∈ upper := by
  rw [upper_iff]
  exact hz.2.2.trans_le (mul_le_of_le_one_left hz.1.le hc)

end
end ConformalQFT.Spacetime.Wick
