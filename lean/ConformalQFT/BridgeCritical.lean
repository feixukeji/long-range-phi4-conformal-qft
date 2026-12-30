import ConformalQFT.BridgeCriticalOrbit
import ConformalQFT.TwistedUniform

/-! # A common bare interval for lattice criticality (§§4.4–4.7)

Fix the terminal side at 29. Tuning and the marked comparison both
allow the bare interval to be chosen before ε. The bounds for passing
to a fixed number of continuum steps only restrict κ. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh Moving
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  Mesh.Quotient.Ordinary.continuousRun Mesh.Quotient.Comparison

theorem critical_window {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hpos : ∀ x, 0 ≤ B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {D : DCutoff} {t : ℝ → ℝ} (hd : UV.Shape D t) (ρ : Mollifier R3) :
    ∃ H ≥ (1:ℝ), ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, ∀ ho : Odd L, ∃ G > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ he : ε ∈ Ioc (0:ℝ) (1/5),
    let S := Moving.actual hs hn ho he κ c
    let b := fixed F L ε
    ε/H ≤ b ∧ b ≤ H*ε ∧
    (∃ ht : 0 < t ε, UV.Normalized (UV.bump D (t ε) ht) (dim ε) ∧
      |b - (UV.bump D (t ε) ht).center L ε| ≤ 1/32 * ε^(3/2:ℝ)) ∧
    (∃ R g m, S.CriticalOrbit R g m) ∧
    ∀ {u : 𝓢(R3,ℝ)},
    (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ)) →
    (∀ x, 1/128 ≤ ‖x‖ → u x = 0) →
    ∀ {w : WeightedKernels}, RepresentsKernel F (power ε) u w →
    ∀ {P : Measure Sm} [IsProbabilityMeasure P], Shell.Gaussian (Band.band F (power ε) L) P →
    1 ≤ (S.late 0).h → ∀ {v : Bulk}, v.InRange (S.late 0) → 0 < v.g.re →
    (∀ R g m, S.CriticalOrbit R g m → Approaches atTop (S.run g m) v) →
    ∀ {ν : ConformalQFT.Law} [IsProbabilityMeasure ν], IsScaleInvariantField (dim ε) ν →
    NonGaussian ν → (∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) →
    (∀ f : Test, HasCompactSupport f → ∀ V : Sm,
      (∀ x, DCutoff.eval V x = ∫ y, prefixLimit F u (power ε) y * f (x-y)) →
      ∀ᶠ r : ℕ in atTop, Tendsto (fun i => (Real.exp ((∫ x, f x * DCutoff.eval V x)/2):ℂ) *
        (Mesh.Quotient.Ordinary.continuousRun L ε (continuumCov F (power ε)) P (v.input w)
          (Volume.window r) f V i).1) atTop (𝓝 ((∫ φ, Real.exp (φ f) ∂ν : ℝ):ℂ))) →
    ∀ g ∈ Ioo 0 G, ∃ m, Critical ε g m ν := by
  have hq : Odd (29:ℕ) := ⟨14,rfl⟩
  obtain ⟨H,hH,κ₁,h₁,htune⟩ := Moving.tuning hs hK hc hr hpos hB hF hn hd ρ
  obtain ⟨κ₂,h₂,hcmp⟩ :=
    Mesh.Quotient.uniform_comparison hs hK hc hr hB hF hn hH hq le_rfl
  let p := patch_cost hs hr hB hF hn
  let s := probe_limit hs hr hB hF hn
  refine ⟨H,hH,min (min κ₁ κ₂) (min (p.choose/64) s.choose),
    lt_min (lt_min h₁ h₂) (lt_min (div_pos p.choose_spec.1 (by norm_num)) s.choose_spec.1),?_⟩
  intro κ hk
  have hκ := hk.2
  simp only [le_min_iff] at hκ
  obtain ⟨⟨hk₁,hk₂⟩,hp,hs'⟩ := hκ
  obtain ⟨c₁,hc₁,ht⟩ := htune κ ⟨hk.1,hk₁⟩
  obtain ⟨c₂,hc₂,hu⟩ := hcmp κ ⟨hk.1,hk₂⟩
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,fun c hcc => ?_⟩
  obtain ⟨hl,hr'⟩ := le_min_iff.mp hcc.2
  obtain ⟨L₀,_,hL⟩ := ht c ⟨hcc.1,hl⟩
  filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop 65536,hu c ⟨hcc.1,hr'⟩]
    with L hL₀ hsize hU ho
  obtain ⟨R,_,G₁,hG₁,hT⟩ := hL L ho hL₀
  obtain ⟨G₂,hG₂,hC⟩ := hU ho
  let G := min G₁ G₂
  have hG : 0 < G := lt_min hG₁ hG₂
  refine ⟨G,hG,?_⟩
  filter_upwards [hT G ⟨hG,min_le_left ..⟩,hC G ⟨hG,min_le_right ..⟩] with ε hdata hcomp
  obtain ⟨he,hpow,_,hlo,hhi,hcenter,hstage,μ,hm,_⟩ := hdata
  obtain ⟨g₀,hg₀⟩ := exists_between hG
  refine ⟨he,hlo,hhi,hcenter,⟨R,g₀,μ g₀,hm g₀ hg₀⟩,?_⟩
  intro u hprofile hz w hw P _ hP hh v hv hvp hlim ν _ hi hng hexp hscalar g hg
  have hcrit := hm g hg
  have hcomparison := hcomp he hpow g hg (fun k => by
    obtain ⟨h₁',h₂',h₃',h₄',_⟩ := hstage g hg k
    exact ⟨h₁',h₂',h₃',h₄'⟩) (μ g) hcrit.1
  exact ⟨μ g,critical_of_comparison hs hc hr hB hF hn he hq le_rfl ho hsize
    ⟨hk.1,hp⟩ ⟨hk.1,hs'⟩ hg.1 hprofile hz hw hP hvp (c := c) hh hcrit hcomparison hv
    (hlim R g (μ g) hcrit) hi hng hexp hscalar⟩

end
end ConformalQFT.Lattice.Bridge
