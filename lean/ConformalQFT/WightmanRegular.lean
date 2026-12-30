import ConformalQFT.WightmanEnergy

/-! The energy and the spatial frequencies are continuous on the open
set of regular characters. These local coordinates permit bounded
spectral cutoffs without a joint unbounded functional calculus. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1150000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : Set (Op H)} {T D : ℝ → bicomm s}

lemma continuous_energy {χ : Characters s} (hχ : χ ∈ regularHeat D) :
    ContinuousAt (energy D) χ :=
  ((continuous_eval (D 1)).norm.continuousAt.log (norm_ne_zero_iff.mpr hχ)).neg

lemma regularHeat_ae [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    {v : H} {μ : Measure (Characters s)} [IsFiniteMeasure μ] (hμ : Rep s v μ)
    (h : Heat D) : ∀ᵐ χ ∂μ, χ ∈ regularHeat D := by
  filter_upwards [heat_spectrum hμ h] with χ hχ
  change χ (D 1) ≠ 0
  rw [hχ 1 zero_le_one]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private lemma smooth_primitive (h : StrongLine T) (s₀ : ℝ) :
    HasDerivAt (fun t => primitive h t * primitive h s₀) (primitive h s₀) 0 := by
  let f (x : ℝ) := T x * primitive h s₀
  have hc : Continuous f := by
    have hc' : Continuous (fun x => primitive h (x+s₀) - primitive h x) :=
      ((primitive_cont h).comp (continuous_id.add continuous_const)).sub (primitive_cont h)
    exact hc'.congr fun x => primitive_add h x s₀
  have he (t : ℝ) : (∫ x in (0:ℝ)..t, f x) = primitive h t * primitive h s₀ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    let ev : bicomm s →L[ℂ] H := (ContinuousLinearMap.apply ℂ H v).comp
      (bicomm s).toSubalgebra.toSubmodule.subtypeL
    change ev (∫ x in (0:ℝ)..t, f x) = _
    rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable ..)]
    rfl
  have hd := integral_deriv hc 0
  rw [funext he,show f 0 = primitive h s₀ by simp [f,h.2.1]] at hd
  exact hd

lemma frequency_formula (h : StrongLine T) {χ : Characters s} {u : ℝ}
    (hu : χ (primitive h u) ≠ 0) :
    frequency (fun x => χ (T x)) = ((χ (T u)-1) / χ (primitive h u)).im := by
  have hz : primitive h 0 = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    rw [primitive_apply,intervalIntegral.integral_same]
    rfl
  have ht := step_slope (smooth_primitive h u) (by simp [hz])
  have ht' : Tendsto (fun n => (((stepSize n)⁻¹:ℝ):ℂ) * χ (primitive h (stepSize n))) atTop
      (𝓝 1) := by
    have he := ((map_continuous χ).continuousAt.tendsto.comp ht).div_const (χ (primitive h u))
    rw [div_self hu] at he
    refine he.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,← Complex.coe_smul,map_smul,smul_eq_mul,map_mul,
      ← mul_assoc,mul_div_cancel_right₀ _ hu]
  have hd (t : ℝ) : χ (T t) - 1 =
      χ (primitive h t) * ((χ (T u)-1) / χ (primitive h u)) := by
    have he := congrArg (fun a => χ a) (primitive_add h t u)
    have he' := congrArg (fun a => χ a) (primitive_add h u t)
    rw [add_comm] at he'
    simp only [map_sub,map_mul] at he he'
    rw [← mul_div_assoc,eq_div_iff hu]
    linear_combination he' - he
  suffices hh : Tendsto (fun n => (stepSize n)⁻¹ * (χ (T (stepSize n))).im) atTop
      (𝓝 (((χ (T u)-1)/χ (primitive h u)).im)) from hh.limsup_eq
  have he := ht'.mul_const ((χ (T u)-1)/χ (primitive h u))
  rw [one_mul] at he
  refine (Complex.continuous_im.continuousAt.tendsto.comp he).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,mul_assoc,← hd,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.sub_im,Complex.one_im,sub_zero]

lemma continuous_frequency (h : StrongLine T) {χ : Characters s} (hχ : χ ∈ regularLine h) :
    ContinuousAt (fun ψ : Characters s => frequency (fun x => ψ (T x))) χ := by
  obtain ⟨u,hu⟩ := hχ
  have hc := (((continuous_eval (T u)).continuousAt.sub
    (continuousAt_const (y := (1:ℂ)))).div (continuous_eval (primitive h u)).continuousAt hu)
  refine (Complex.continuous_im.continuousAt.comp hc).congr ?_
  filter_upwards [(continuous_eval (primitive h u)).continuousAt.eventually_ne hu] with ψ hψ
  exact (frequency_formula h hψ).symm

end
end ConformalQFT.Spacetime.Spectral
