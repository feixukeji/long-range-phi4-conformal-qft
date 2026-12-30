import ConformalQFT.WightmanSwap

/-! Dilating a fixed probability density gives Euclidean smoothings at
any small radius. Scale invariance controls the exponential moment
without a loss from differentiating the smoothing kernel. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1000000
variable {ν : Law} {Δ r : ℝ} {n : ℕ}

def baseTest := delta 1 0 0

def smoothTest (hr : 0 < r) : Test :=
  (r^3)⁻¹ • (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))) baseTest)

lemma smooth_apply (hr : 0 < r) (x : R3) :
    smoothTest hr x = (r^3)⁻¹ * baseTest (r⁻¹ • x) := rfl

def smoothTests (n : ℕ) (hr : 0 < r) : Tests n := fun _ => smoothTest hr

lemma smooth_local (n : ℕ) (hr : 0 < r) : Localized r (smoothTests n hr) := by
  have hb : Inside (Metric.ball (0:R3) 1) baseTest := by
    simpa [stepSize,baseTest] using delta_local 1 0 0
  have hc : Continuous (fun y : R3 => r • y) := by fun_prop
  have h : tsupport (smoothTest hr) ⊆ (fun y => r • y) '' tsupport baseTest := by
    refine closure_minimal ?_ ((show IsCompact (tsupport baseTest) from hb.1).image hc).isClosed
    intro x hx
    refine ⟨r⁻¹ • x,subset_tsupport _ ?_,smul_inv_smul₀ hr.ne' _⟩
    exact fun h => hx (by rw [smooth_apply,h,mul_zero])
  intro i
  refine ⟨((show IsCompact (tsupport baseTest) from hb.1).image hc).of_isClosed_subset
    (isClosed_tsupport _) h,h.trans ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp (hb.2 hy))

lemma smooth_pos (hr : 0 < r) (a : Sites n) : 0 ≤ testProduct (smoothTests n hr) a := by
  refine Finset.prod_nonneg fun i _ => ?_
  rw [smoothTests,smooth_apply]
  exact mul_nonneg (by positivity) ((pointBump 0).nonneg_normed (μ := volume) _)

lemma smooth_mass (n : ℕ) (hr : 0 < r) : ∫ a, testProduct (smoothTests n hr) a = 1 := by
  refine prod_integral _ fun i => ?_
  simp only [smoothTests,smooth_apply]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (⇑baseTest) hr.le,
    show Module.finrank ℝ R3 = 3 by simp,smul_eq_mul,
    show (∫ x, baseTest x) = 1 from (pointBump 0).integral_normed,
    mul_one,inv_mul_cancel₀ (by positivity)]

def smoothMoment (ν : Law) : ℝ := 1 + ∫ φ, Real.exp |φ baseTest| ∂ν

lemma smoothMoment_pos (ν : Law) : 0 < smoothMoment ν :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => (Real.exp_pos _).le)

lemma smooth_exp (hi : IsScaleInvariantField Δ ν) (n : ℕ) (hr : 0 < r) :
    Exponential ν (r^Δ)⁻¹ (smoothMoment ν) (smoothTests n hr) := by
  let g : Test := (r^Δ) • smoothTest hr
  have h := hi.scale r hr 1 (fun _ => baseTest) (fun _ => g) (fun _ x => by
    simp only [g,smul_apply,smul_eq_mul,smooth_apply,
      show Module.finrank ℝ R3 = 3 by simp,Real.rpow_sub hr,Real.rpow_natCast,
      div_eq_mul_inv,mul_assoc])
  let A (u : Fin 1 → ℝ) := Real.exp |u 0|
  have ha : Measurable A := (measurable_pi_apply 0).abs.exp
  have hm (f : Test) : Measurable (fun φ : Config => fun _ : Fin 1 => φ f) :=
    measurable_pi_lambda _ fun _ => (FieldBorel.cont_ev _).measurable
  have he := congrArg (fun μ => ∫ y, A y ∂μ) h
  rw [integral_map (hm _).aemeasurable ha.aestronglyMeasurable,
    integral_map (hm _).aemeasurable ha.aestronglyMeasurable] at he
  intro i
  unfold smoothMoment
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  apply le_of_eq
  simpa only [A,g,smoothTests,map_smul,smul_eq_mul,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr Δ),div_inv_eq_mul,mul_comm (r^Δ)] using he

end
end ConformalQFT.Spacetime.Wick
