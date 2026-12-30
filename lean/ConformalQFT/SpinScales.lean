import ConformalQFT.SpinScalesFamily
import ConformalQFT.SpinScalesMoment

/-! From uniform Laplace estimates on successive scale intervals to moments
and characteristic functionals along all positive real scales. -/

namespace ConformalQFT.Lattice

open MeasureTheory ConformalPhi4 Filter Topology Set ProbabilityTheory

namespace SpinScales

lemma intervals {L : ℝ} (hL : 1 < L) {P : ℝ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (1:ℝ) L, P (L^n*r)) : ∀ᶠ Λ in atTop, P Λ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (L^N)] with Λ hΛ
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_pow₀ hL.le).trans hΛ) hL
  have hN' : N ≤ n := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hL).mp (hΛ.trans_lt hn'))
  have hpos := pow_pos (zero_lt_one.trans hL) n
  have hr : Λ / L^n ∈ Icc (1:ℝ) L := by
    rw [pow_succ, mul_comm] at hn'
    exact ⟨(one_le_div hpos).mpr hn, (div_le_iff₀ hpos).mpr hn'.le⟩
  simpa only [mul_div_cancel₀ _ hpos.ne'] using hN n hN' _ hr

lemma scalar (Δ Λ t : ℝ) (f : Test) (σ : Spin) :
    sampled Δ Λ (t • f) σ = t * sampled Δ Λ f σ := by
  rw [sampled, sampled, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  change _ * (t * f (Λ⁻¹ • embed z)) = _
  ring

end SpinScales

/-- The scale invariance needed for the uniform hypothesis is isolated in
`SpinScales.mesh_interval`. The implication below uses just that hypothesis
and exponential integrability of the limiting field. -/
theorem tests_of_laplace {π : State} [IsProbabilityMeasure π] {ν : Law} [IsProbabilityMeasure ν]
    {Δ L : ℝ} (hL : 1 < L)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hl : ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (1:ℝ) L,
      Integrable (fun σ => Real.exp (sampled Δ (L^n*r) f σ)) π ∧
      |(∫ σ, Real.exp (sampled Δ (L^n*r) f σ) ∂π) - ∫ φ, Real.exp (φ f) ∂ν| < δ) :
    (∀ f : Test, HasCompactSupport f → Tendsto (fun Λ => ∫ σ, (sampled Δ Λ f σ)^2 ∂π)
      atTop (𝓝 (∫ φ, (φ f)^2 ∂ν))) ∧
    (∀ f : Test, HasCompactSupport f → Tendsto (fun Λ => ∫ σ, phase (sampled Δ Λ f σ) ∂π)
      atTop (𝓝 (∫ φ, phase (φ f) ∂ν))) := by
  have ht (f : Test) (hf : HasCompactSupport f) (t δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ Λ in atTop, t ∈ integrableExpSet (sampled Δ Λ f) π ∧
        dist (mgf (sampled Δ Λ f) π t) (mgf (fun φ => φ f) ν t) < δ := by
    have hc : HasCompactSupport (t • f : Test) :=
      HasCompactSupport.smul_left (f := fun _ => t) hf
    refine SpinScales.intervals hL ?_
    simpa only [SpinScales.scalar, Real.dist_eq, mgf, integrableExpSet, mem_ofPred_eq,
      map_smul, smul_eq_mul] using hl (t • f) hc δ hδ
  have hy (f : Test) (t : ℝ) : t ∈ integrableExpSet (fun φ => φ f) ν := by
    simpa only [integrableExpSet, mem_ofPred_eq, map_smul, smul_eq_mul] using he (t • f)
  have hi (f : Test) (hf : HasCompactSupport f) (t : ℝ) :
      ∀ᶠ Λ in atTop, t ∈ integrableExpSet (sampled Δ Λ f) π := (ht f hf t 1 one_pos).mono
        fun _ h => h.1
  have hm (f : Test) (hf : HasCompactSupport f) (t : ℝ) :
      Tendsto (fun Λ => mgf (sampled Δ Λ f) π t) atTop (𝓝 (mgf (fun φ => φ f) ν t)) :=
    Metric.tendsto_nhds.mpr fun δ hδ => (ht f hf t δ hδ).mono fun _ h => h.2
  constructor
  · intro f hf
    exact SpinScales.second_of_laplace (X := fun Λ => sampled Δ Λ f) (hy f) (hi f hf) (hm f hf)
  · intro f hf
    exact characteristic_of_laplace (Ω := fun _ : ℝ => Spin) (μ := fun _ => π)
      (X := fun Λ => sampled Δ Λ f) (hy f) (hi f hf) (hm f hf)

end ConformalQFT.Lattice
