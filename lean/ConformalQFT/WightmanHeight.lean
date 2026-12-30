import ConformalQFT.WightmanTensor

/-! The vertical approach to the real boundary, with the i-th point
at imaginary time (i+1/2)t. The half step makes adjacent points across
the reflection plane have the same spacing as the other points. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {n : ℕ} {w : ℂ} {x : Sites n}

def ticks (i : Fin n) := (i.val:ℝ)+1/2
def clock (n : ℕ) : Sites n := fun i => ticks i • e₀
def plane (w : ℂ) (x : Sites n) : Points n :=
  fun i => realPt (x i) + w • realPt (clock n i)

lemma ticks_pos (i : Fin n) : 1/2 ≤ ticks i := by unfold ticks; simp
lemma ticks_le (i : Fin n) : ticks i ≤ n := by
  unfold ticks
  have h : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n from i.isLt)
  linarith
lemma ticks_gap {i j : Fin n} (h : i < j) : 1 ≤ ticks j - ticks i := by
  have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold ticks
  linarith

lemma plane_time (w : ℂ) (x : Sites n) (i : Fin n) :
    plane w x i 0 = (x i 0:ℂ)+w*ticks i := by simp [plane,clock,realPt]

lemma plane_shift (w : ℂ) (s : ℝ) (x : Sites n) :
    plane (w+s) x = plane w (x+s • clock n) := by
  funext i j
  simp only [plane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realPt,PiLp.add_apply,
    PiLp.smul_apply,Complex.ofReal_add,Complex.ofReal_mul]
  ring

@[fun_prop] lemma plane_continuous (w : ℂ) : Continuous (plane (n := n) w) := by
  unfold plane realPt
  fun_prop

lemma plane_analytic (x : Sites n) (w : ℂ) : AnalyticAt ℂ (fun u => plane u x) w :=
  analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)

lemma plane_height (r : ℝ) (x : Sites n) :
    plane (height r) x = fun i => above (x i) (ticks i*r) := by
  funext i j
  fin_cases j <;> simp [plane,realPt,clock,height,above]
  ring

lemma plane_start (r : ℝ) (x : Sites n) :
    plane (height r) x = offset (timeStep (r/2)) (fun i => above (x i) ((i.val:ℝ)*r)) := by
  rw [plane_height]
  funext i j
  fin_cases j <;> simp [ticks,offset,timeStep,wick,above]
  ring

lemma plane_space (w : ℂ) (x : Sites n) (i : Fin n) : spatial (plane w x i) = 0 := by
  simp [spatial,plane,realPt,clock]
lemma plane_space_sub (w : ℂ) (x : Sites n) (i j : Fin n) :
    spatial (plane w x j-plane w x i) = 0 := by
  simp [spatial,plane,realPt,clock]

lemma plane_buffer (x : Sites n) (hw : 0 < w.im) {r : ℝ} (hr' : 2*r < w.im) :
    plane w x ∈ buffer n r := by
  constructor
  · intro i
    rw [step_gap,plane_space,plane_time]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add]
    exact lt_of_lt_of_le (by linarith : r < w.im*(1/2))
      (mul_le_mul_of_nonneg_left (ticks_pos _) hw.le)
  intro i j hij
  rw [step_gap,plane_space_sub,Pi.sub_apply,plane_time,plane_time]
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,← mul_sub]
  exact hr'.trans_le (le_mul_of_one_le_right hw.le (ticks_gap hij))

lemma plane_mem (x : Sites n) (hw : 0 < w.im) : plane w x ∈ buffer n 0 :=
  plane_buffer x hw (by simpa)

def scaleR (n : ℕ) (w : ℂ) := 17/w.im + 1 + n*‖w‖

lemma scaleR_gt (n : ℕ) (hw : 0 < w.im) : 1 < scaleR n w := by
  unfold scaleR
  linarith [show 0 < 17/w.im by positivity,show 0 ≤ (n:ℝ)*‖w‖ by positivity]

lemma plane_window (hw : 0 < w.im) (x : Sites n) :
    plane w x ∈ window n (scaleR n w * (1+‖x‖)) := by
  have h₁ := scaleR_gt n hw
  have h₂ := (zero_lt_one.trans h₁)
  have h₃ : scaleR n w ≤ scaleR n w * (1+‖x‖) :=
    le_mul_of_one_le_right h₂.le (le_add_of_nonneg_right (norm_nonneg _))
  constructor
  · refine plane_buffer x hw ?_
    rw [← mul_div_assoc,div_lt_iff₀' (by positivity)]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h₃ hw.le)
    unfold scaleR
    rw [add_mul,add_mul,div_mul_cancel₀ _ hw.ne']
    linarith [show 0 ≤ (n:ℝ)*‖w‖*w.im by positivity]
  intro i
  rw [plane_time]
  refine (norm_add_le ..).trans_lt ?_
  have ht : 0 ≤ ticks i := by linarith [ticks_pos i]
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht,mul_add,mul_one]
  have hx := (PiLp.norm_apply_le (x i) 0).trans (norm_le_pi_norm x i)
  have h₄ := le_mul_of_one_le_left (norm_nonneg x) h₁.le
  have h₅ := mul_le_mul_of_nonneg_left (ticks_le i) (norm_nonneg w)
  unfold scaleR at *
  linarith [show 0 < 17/w.im by positivity]

lemma box_scale (n : ℕ) (hw : w ∈ stripBox) : w.im*scaleR n w ≤ 20+8*n := by
  have h := (Complex.norm_le_abs_re_add_abs_im w).trans (show |w.re|+|w.im| ≤ 4 by
    rw [abs_of_pos hw.1]; linarith [hw.2.1,hw.2.2])
  unfold scaleR
  rw [mul_add,mul_add,mul_div_cancel₀ _ hw.1.ne']
  have h' := mul_le_mul hw.2.1.le h (norm_nonneg _) (by norm_num)
  linarith [hw.2.1,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n)]

end
end ConformalQFT.Spacetime.Wick
