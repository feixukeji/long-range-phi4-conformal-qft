import ConformalQFT.WightmanAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-! Continuous characters of a line, with measurable recovery of the
frequency. An integrated character is differentiable even before
differentiability of the original character has been established. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 950000

def stepSize (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

lemma step_tendsto : Tendsto stepSize atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · simpa only [one_div] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change 0 < ((n:ℝ)+1)⁻¹
  positivity

lemma step_slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E} {a : E}
    (h : HasDerivAt F a 0) (h0 : F 0 = 0) :
    Tendsto (fun n => (stepSize n)⁻¹ • F (stepSize n)) atTop (𝓝 a) := by
  simpa only [Function.comp_def,zero_add,h0,sub_zero] using
    h.tendsto_slope_zero_right.comp step_tendsto

def frequency (f : ℝ → ℂ) :=
  limsup (fun n => (stepSize n)⁻¹ * (f (stepSize n)).im) atTop

lemma frequency_measurable {X : Type} [MeasurableSpace X] (f : X → ℝ → ℂ)
    (hf : ∀ t, Measurable (fun x => f x t)) : Measurable (fun x => frequency (f x)) := by
  unfold frequency
  exact Measurable.limsup (f := fun n x => (stepSize n)⁻¹ * (f x (stepSize n)).im)
    (fun n => measurable_const.mul (Complex.continuous_im.measurable.comp (hf _)))

lemma integral_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : Continuous f) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private lemma character_deriv {f : ℝ → ℂ} (hc : Continuous f) (h0 : f 0 = 1)
    (hm : ∀ x y, f (x+y) = f x * f y) :
    ∃ d : ℂ, ∀ x, HasDerivAt f (f x*d) x := by
  let F (s : ℝ) := ∫ t in (0:ℝ)..s, f t
  obtain ⟨s,hs⟩ : ∃ s, F s ≠ 0 := by
    by_contra! h
    have hd : HasDerivAt F (f 0) 0 := integral_deriv hc _
    rw [funext h] at hd
    exact one_ne_zero (h0.symm.trans (hd.unique (hasDerivAt_const ..)))
  have he (x : ℝ) : f x = (F (x+s)-F x) / F s := by
    rw [eq_div_iff hs]
    unfold F
    rw [← intervalIntegral.integral_const_mul,eq_sub_iff_add_eq']
    simp_rw [← hm x]
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..)
      (hc.intervalIntegrable ..)
  refine ⟨(f s-1)*(F s)⁻¹, fun x => ?_⟩
  have hd := (((integral_deriv hc (x+s)).scomp x ((hasDerivAt_id' x).add_const s)).sub
    (integral_deriv hc x)).mul_const (F s)⁻¹
  rw [hm x s, one_smul] at hd
  refine (hd.congr_of_eventuallyEq (f₁ := f) (Eventually.of_forall fun y => ?_)).congr_deriv
    (by ring)
  exact (he y).trans (div_eq_mul_inv ..)

lemma line_character {f : ℝ → ℂ} (hc : Continuous f) (h0 : f 0 = 1)
    (hm : ∀ x y, f (x+y) = f x * f y) (hn : ∀ t, ‖f t‖ = 1) (t : ℝ) :
    f t = Complex.exp ((frequency f * t : ℝ) * (Complex.I : ℂ)) := by
  obtain ⟨d,hd⟩ := character_deriv hc h0 hm
  have he (u : ℝ) : f u = Complex.exp (u*d) := by
    let F (x : ℝ) := f x * Complex.exp (-(x:ℂ)*d)
    have hF (x : ℝ) : HasDerivAt F 0 x := by
      have h := (hd x).mul ((Complex.ofRealCLM.hasDerivAt (x := x)).neg.mul_const d).cexp
      convert h using 1 <;> try rfl
      simp only [Complex.ofRealCLM_apply,Complex.ofReal_one]
      ring
    have h := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt)
      (fun x => (hF x).deriv) u 0
    simp only [F,h0,Complex.ofReal_zero,zero_mul,Complex.exp_zero,neg_mul,
      Complex.exp_neg,← div_eq_mul_inv,div_one] at h
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h
  have hr := hn 1
  rw [he,Complex.ofReal_one,one_mul,Complex.norm_exp,Real.exp_eq_one_iff] at hr
  have hf : frequency f = d.im := by
    have h := (hd 0).sub_const (f 0)
    rw [h0,one_mul] at h
    have ht := Complex.continuous_im.continuousAt.tendsto.comp
      (step_slope h (by simp [h0]))
    simpa [frequency, Function.comp_def,Complex.real_smul] using ht.limsup_eq
  rw [he,hf]
  congr 1
  apply Complex.ext <;> simp [hr,mul_comm]

end
end ConformalQFT.Spacetime.Spectral
