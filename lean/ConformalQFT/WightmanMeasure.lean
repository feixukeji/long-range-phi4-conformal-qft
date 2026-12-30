import ConformalQFT.WightmanEvolution

/-! Adjoint, spectral measure and continuity of the closed-tube
translation operators on the full Euclidean Hilbert space. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1400000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Word → H} {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {z w : TubePoint}

def reflectZ (z : TubePoint) : TubePoint := fun i => -conj (z i)

@[simp] lemma imag_reflect (z : TubePoint) : imag (reflectZ z) = imag z := by
  ext; simp [imag,reflectZ]

lemma reflect_closed (h : z ∈ closedUpper) : reflectZ z ∈ closedUpper := by
  change imag _ ∈ forward
  rw [imag_reflect]
  exact h

lemma reflect_phase (p : R3) (z : TubePoint) : phase p (reflectZ z) = conj (phase p z) := by
  unfold phase reflectZ
  rw [← Complex.exp_conj]
  simp only [map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

lemma evolve_zero (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) : evolve V 0 = 1 := by
  have hz : wick 0 = 0 := by funext i; fin_cases i <;> simp [wick]
  rw [← hz,evolve_wick hi hc hv (by simp),trans_zero hi hv]

lemma evolve_star (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (hz : z ∈ closedUpper) :
    star (evolve V z) = evolve V (reflectZ z) := by
  have hs := shifts_abelian hi hv
  have he (n) : approx V n (reflectZ z) = star (approx V n z) := by
    refine eval_ext hs fun χ => ?_
    rw [eval_star,approx_eval hs,approx_eval hs,reflect_phase]
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (evolve_limit hi hc hv hz w))
    (((evolve_limit hi hc hv (reflect_closed hz) v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := w))).congr
      fun n => ?_)
  rw [he]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

lemma evolve_measure (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (v : H) :
    ∃ ρ : Measure R3, IsFiniteMeasure ρ ∧ ρ forwardᶜ = 0 ∧
      ∀ z ∈ closedUpper, ⟪v,evolve V z v⟫_ℂ = ∫ p, phase p z ∂ρ := by
  let _ : MeasurableSpace (Waves V) := borel _
  have : BorelSpace (Waves V) := ⟨rfl⟩
  have hs := shifts_abelian hi hv
  obtain ⟨μ,hμ,hr⟩ := joint_measure hs v
  have hm := momentum_measurable V
  refine ⟨μ.map (momentum V),inferInstance,?_,fun z hz => ?_⟩
  · rw [Measure.map_apply hm forward_closed.measurableSet.compl]
    exact ae_iff.mp (show ∀ᵐ χ ∂μ, momentum V χ ∈ forward from
      (good_ae hr hi hc hv).mono fun _ h => momentum_cone h)
  rw [integral_map hm.aemeasurable (continuous_phase z).aestronglyMeasurable]
  have ht : Tendsto (fun n => ∫ χ, χ (approx V n z) ∂μ) atTop
      (𝓝 (∫ χ, phase (momentum V χ) z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (Spectral.continuous_eval _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ψ => (eval_le ψ _).trans (approx_norm hs n hz)) ?_
    exact (good_ae hr hi hc hv).mono fun _ hχ => approx_limit hχ z
  simp_rw [hr _] at ht
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (evolve_limit hi hc hv hz v)) ht

lemma scalar_continuous {ρ : Measure R3} [IsFiniteMeasure ρ] (hρ : ρ forwardᶜ = 0) :
    ContinuousOn (fun z => ∫ p, phase p z ∂ρ) closedUpper := by
  intro z hz
  have hh : ∀ᵐ p ∂ρ, p ∈ forward := ae_iff.mpr hρ
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun w => (continuous_phase w).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun _ hw => hh.mono fun _ hp => phase_bound hp hw)
    (integrable_const _) (ae_of_all _ fun p =>
      (continuous_phase_right p).continuousAt.continuousWithinAt.tendsto)

lemma evolve_continuous (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (v : H) : ContinuousOn (fun z => evolve V z v) closedUpper := by
  obtain ⟨ρ,hρ,hf,he⟩ := evolve_measure hi hc hv v
  have hh : ContinuousOn (fun z => ⟪v,evolve V z v⟫_ℂ) closedUpper :=
    (scalar_continuous hf).congr he
  have h (a b : TubePoint) (ha : a ∈ closedUpper) (hb : b ∈ closedUpper) :
      ⟪evolve V a v,evolve V b v⟫_ℂ = ⟪v,evolve V (reflectZ a+b) v⟫_ℂ := by
    rw [evolve_add hi hc hv (reflect_closed ha) hb,← evolve_star hi hc hv ha,
      ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right ..).symm
  have ht {f g : TubePoint → TubePoint} (h₁ : Continuous f) (h₂ : Continuous g)
      (h₃ : MapsTo f closedUpper closedUpper) (h₄ : MapsTo g closedUpper closedUpper) :
      ContinuousOn (fun z => RCLike.re ⟪evolve V (f z) v,evolve V (g z) v⟫_ℂ) closedUpper := by
    have hd : Continuous reflectZ := continuous_pi fun i =>
      (Complex.continuous_conj.comp (continuous_apply i)).neg
    have ht' := hh.comp ((hd.comp h₁).add h₂).continuousOn (fun x hx =>
      closedUpper_add (reflect_closed (h₃ hx)) (h₄ hx))
    exact (Complex.continuous_re.comp_continuousOn ht').congr fun z hz =>
      congrArg Complex.re (h _ _ (h₃ hz) (h₄ hz))
  intro z hz
  have hd : ContinuousOn (fun w => ‖evolve V w v - evolve V z v‖^2) closedUpper := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((ht continuous_id continuous_id (mapsTo_id _) (mapsTo_id _)).sub
      (continuousOn_const.mul (ht continuous_id continuous_const (mapsTo_id _) (fun _ _ => hz)))).add
        continuousOn_const
  have hlim := (hd.sqrt z hz).tendsto
  simp only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Real.sqrt_zero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim

end
end ConformalQFT.Spacetime.Wick
