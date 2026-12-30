import ConformalQFT.WightmanCone

/-! Continuous bounded approximations to the joint momentum on the
compact spectrum. Raise the time component to the cone when necessary.
This correction is continuous and fixes every limiting momentum. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Word → H} {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {hi : IsScaleInvariantField Δ ν} {hc : HasPointwiseCorrelations ν S}
    {hv : RealizesWords ν V}

def projectCone (a b c : ℝ) : R3 :=
  WithLp.toLp 2 ![max a (Real.sqrt (b^2+c^2)),b,c]

lemma project_mem (a b c : ℝ) : projectCone a b c ∈ forward := by
  let r := Real.sqrt (b^2+c^2)
  have hp : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨hp.trans (le_max_right a r),?_⟩
  change b^2+c^2-(max a r)^2 ≤ 0
  have he : r^2 = b^2+c^2 := Real.sq_sqrt (by positivity)
  rw [sub_nonpos,← he]
  exact pow_le_pow_left₀ hp (le_max_right ..) 2

lemma project_eq {x : R3} (hx : x ∈ forward) : projectCone (x 0) (x 1) (x 2) = x := by
  have h : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) ≤ x 0 :=
    Real.sqrt_le_iff.mpr ⟨hx.1,sub_nonpos.mp hx.2⟩
  unfold projectCone
  rw [max_eq_left h]
  ext i
  fin_cases i <;> rfl

lemma project_cont : Continuous (fun p : ℝ × ℝ × ℝ => projectCone p.1 p.2.1 p.2.2) := by
  unfold projectCone
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

def num (T : ℝ → Operators V) (n : ℕ) (χ : Waves V) :=
  -((stepSize n)⁻¹ * (χ (T (stepSize n))).im)

def finiteWave (V : Word → H) (n : ℕ) (χ : Waves V) :=
  projectCone ((stepSize n)⁻¹ * (1-(χ (heat V (stepSize n))).re))
    (num (line V e₁) n χ) (num (line V e₂) n χ)

lemma finiteWave_cont (V : Word → H) (n : ℕ) : Continuous (finiteWave V n) := by
  have h (T : ℝ → Operators V) : Continuous (num T n) :=
    (continuous_const.mul (Complex.continuous_im.comp (Spectral.continuous_eval _))).neg
  exact project_cont.comp ((continuous_const.mul (continuous_const.sub
    (Complex.continuous_re.comp (Spectral.continuous_eval _)))).prodMk ((h _).prodMk (h _)))

private lemma num_limit {T : ℝ → Operators V} {h : StrongLine T} {χ : Waves V}
    (hχ : χ ∈ regularLine h) : Tendsto (fun n => num T n χ) atTop (𝓝 (-waveNum T χ)) := by
  let p := waveNum T χ
  have he (t : ℝ) : (χ (T t)).im = Real.sin (p*t) := by
    rw [regularLine_value h hχ]
    rw [Complex.exp_ofReal_mul_I_im]
    rfl
  have hd : HasDerivAt (fun t => Real.sin (p*t)) p 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul p).sin
  unfold num
  simp_rw [he]
  exact (step_slope hd (by simp)).neg

lemma finiteWave_limit {χ : Waves V} (hχ : χ ∈ good hi hc hv) :
    Tendsto (fun n => finiteWave V n χ) atTop (𝓝 (momentum V χ)) := by
  let E := energy (heat V) χ
  have he (n : ℕ) : (χ (heat V (stepSize n))).re = Real.exp (-stepSize n * E) := by
    rw [regularHeat_value (heat_law hi hc hv) hχ.1.1 (show 0 ≤ stepSize n by
      unfold stepSize; positivity)]
    rfl
  have hd : HasDerivAt (fun t => 1-Real.exp (-t*E)) E 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).neg.mul_const E).exp.const_sub 1)
  have ht : Tendsto (fun n => (stepSize n)⁻¹ * (1-(χ (heat V (stepSize n))).re)) atTop (𝓝 E) := by
    simp_rw [he]
    exact step_slope hd (by simp)
  have hl := project_cont.continuousAt.tendsto.comp
    (ht.prodMk_nhds ((num_limit hχ.1.2).prodMk_nhds (num_limit hχ.2)))
  rw [← project_eq (momentum_cone hχ)]
  exact hl

lemma momentum_measurable (V : Word → H) [MeasurableSpace (Waves V)] [BorelSpace (Waves V)] :
    Measurable (momentum V) := by
  have h (T : ℝ → Operators V) : Measurable (waveNum T) :=
    frequency_measurable _ fun t => (Spectral.continuous_eval (T t)).measurable
  unfold momentum
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i => ?_)
  fin_cases i
  · exact energy_measurable _
  · exact (h _).neg
  exact (h _).neg

end
end ConformalQFT.Spacetime.Wick
