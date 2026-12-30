import ConformalQFT.WightmanSchwartz

/-! A holomorphic translation parameter, evaluated at imaginary height.
The derivative in its real direction is a line derivative in the real
configuration variables. Schwarz bounds control both derivatives. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1300000
variable {n p : ℕ} {C t : ℝ} {v : Sites n}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {F : ℂ → Sites n → H}

def height (t : ℝ) := (t:ℂ)*Complex.I
@[simp] lemma height_im (t : ℝ) : (height t).im = t := by simp [height]
@[simp] lemma height_re (t : ℝ) : (height t).re = 0 := by simp [height]

def rayDeriv (F : ℂ → Sites n → H) (t : ℝ) (x : Sites n) :=
  deriv (fun w => F w x) (height t)

def stripBox := {w : ℂ | 0 < w.im ∧ w.im < 2 ∧ |w.re| < 2}

lemma height_box (ht : t ∈ Ioc (0:ℝ) 1) : height t ∈ stripBox := by
  simp only [stripBox,mem_ofPred,height_im,height_re,abs_zero]
  exact ⟨ht.1,by linarith [ht.2],by norm_num⟩

variable (ha : ∀ x w, 0 < w.im → DifferentiableAt ℂ (fun u => F u x) w)
    (hc : ∀ w : ℂ, 0 < w.im → Continuous (F w))
    (hs : ∀ (w : ℂ), 0 < w.im → ∀ (s : ℝ) x, F (w+s) x = F w (x+s • v))
    (hb : ∀ w ∈ stripBox, ∀ x, w.im^p * ‖F w x‖ ≤ C * weight p x)

omit [CompleteSpace H] in
include ha in
lemma height_deriv (ht : 0 < t) (x : Sites n) :
    HasDerivAt (fun r => F (height r) x) (Complex.I • rayDeriv F t x) t := by
  have h := (ha x (height t) (by simpa)).hasDerivAt
  have hh : HasDerivAt height Complex.I t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using!
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  exact h.scomp t hh

omit [CompleteSpace H] in
include ha hs in
lemma space_deriv (ht : 0 < t) (x : Sites n) :
    HasLineDerivAt ℝ (F (height t)) (rayDeriv F t x) x v := by
  have ht' : 0 < (height t).im := by simpa
  have h := (ha x (height t) ht').hasDerivAt
  have hh : HasDerivAt (fun s : ℝ => height t+s) (1:ℂ) 0 := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_add (height t)
  have H' := h.scomp_of_eq (0:ℝ) hh (by simp)
  simpa only [HasLineDerivAt,one_smul,Function.comp_def,hs _ ht',rayDeriv] using H'

omit [CompleteSpace H] in
include ha hs hc in
lemma ray_cont_meas (ht : 0 < t) : AEStronglyMeasurable (rayDeriv F t) volume := by
  let A (j : ℕ) (x : Sites n) :=
    (stepSize j)⁻¹ • (F (height t) (x+stepSize j • v) - F (height t) x)
  have h := hc (height t) (by simpa)
  have h₁ (j) : Continuous (A j) := by unfold A; fun_prop
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := A)
    (fun j => (h₁ j).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hh : HasDerivAt (fun s : ℝ => F (height t) (x+s • v)) (rayDeriv F t x) 0 :=
    space_deriv ha hs ht x
  simpa only [A,Function.comp_def,zero_add,zero_smul,add_zero] using!
    hh.tendsto_slope_zero_right.comp step_tendsto

def cost (C : ℝ) (p : ℕ) (t : ℝ) := (C/(t/2)^p + C/(t/2)^p)/(t/4)

omit [CompleteSpace H] in
include ha hb in
lemma ray_control (ht : t ∈ Ioc (0:ℝ) 1) {s : ℝ} (hs : s ∈ Metric.ball t (t/4))
    (x : Sites n) : ‖rayDeriv F s x‖ ≤ cost C p t * weight p x := by
  have ht₀ := ht.1
  have h₀ := weight_pos p x
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  have h (w : ℂ) (hw : w ∈ Metric.ball (height s) (t/4)) :
      w ∈ stripBox ∧ t/2 ≤ w.im := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    have h₁ := (Complex.abs_im_le_norm _).trans_lt hw
    have h₂ := (Complex.abs_re_le_norm _).trans_lt hw
    rw [Complex.sub_im,height_im,abs_lt] at h₁
    rw [Complex.sub_re,height_re,sub_zero] at h₂
    refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> linarith [ht.2]
  have hB (w : ℂ) (hw : w ∈ Metric.ball (height s) (t/4)) :
      ‖F w x‖ ≤ C/(t/2)^p * weight p x := by
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h w hw).2 _)
      (norm_nonneg _)).trans (hb _ (h w hw).1 x)
  refine (Complex.norm_deriv_le_div_of_mapsTo_ball
    (f := fun w => F w x) (c := height s) (R₁ := t/4)
    (R₂ := C/(t/2)^p * weight p x + C/(t/2)^p * weight p x)
    (fun w hw => (ha _ _ (h w hw).1.1).differentiableWithinAt) ?_ (by positivity)).trans_eq ?_
  · intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (add_le_add (hB w hw) (hB _ (Metric.mem_ball_self (by positivity))))
  unfold cost; ring

end
end ConformalQFT.Spacetime.Wick
