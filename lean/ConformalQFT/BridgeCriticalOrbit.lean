import ConformalQFT.TwistCritical
import ConformalQFT.TwistObserve
import ConformalQFT.TwistPass

/-! The two Laplace limits on a tuned trajectory. The comparison gives
the fixed-spacing limit directly. For varying tests, the large-window
scalar identifies the real limit supplied by the same comparison. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh Moving
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  Mesh.Quotient.Ordinary.meshRun Mesh.Quotient.Ordinary.continuousRun signedLaw

theorem critical_of_comparison {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c R g m : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5))
    {q L : ℕ} [NeZero q] (hq : Odd q) (hq' : 29 ≤ q) (ho : Odd L) (hl : 65536 ≤ L)
    (hk : κ ∈ Ioc 0 ((patch_cost hs hr hB hF hn).choose/64))
    (hk' : κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose)
    (hg : 0 < g) {u : 𝓢(R3,ℝ)}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    {w : WeightedKernels} (hw : RepresentsKernel F (power ε) u w)
    {P : Measure Sm} [IsProbabilityMeasure P] (hP : Shell.Gaussian (Band.band F (power ε) L) P)
    {v : Bulk} (hp : 0 < v.g.re) :
    let S := Moving.actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    1 ≤ (S.late 0).h → S.CriticalOrbit R g m → Mesh.Quotient.Comparison hs S hq g m →
    v.InRange (S.late 0) → Approaches atTop (S.run g m) v →
    ∀ {ν : ConformalQFT.Law} [IsProbabilityMeasure ν], IsScaleInvariantField (dim ε) ν →
    NonGaussian ν → (∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) →
    (∀ f : Test, HasCompactSupport f → ∀ V : Sm,
      (∀ x, DCutoff.eval V x = ∫ y, prefixLimit F u (power ε) y * f (x-y)) →
      ∀ᶠ r : ℕ in atTop, Tendsto (fun i => (Real.exp ((∫ x, f x * DCutoff.eval V x)/2):ℂ) *
        (Mesh.Quotient.Ordinary.continuousRun L ε (continuumCov F (power ε)) P (v.input w)
          (Volume.window r) f V i).1) atTop (𝓝 ((∫ φ, Real.exp (φ f) ∂ν : ℝ):ℂ))) →
    Critical ε g m ν := by
  intro S inst hh hcrit hcmp hv hlim ν _ hi hng hexp hscalar
  refine Mesh.Quotient.critical_of_twisted he hg hi hng hexp hq ho (by omega)
    (Mesh.Quotient.fixed_limit hs hc hB hF hn he hk.1 hq hq' ho hl hg
      (c := c) hcrit.1 hcmp) ?_
  intro k l ht ht' f f' hf A hA hA'
  have hsupp : HasCompactSupport f' :=
    hA.of_isClosed_subset (isClosed_tsupport _) (Wrap.support_limit hf hA hA')
  obtain ⟨V,hV,r,hr',hwin⟩ := Mesh.Quotient.varying_limit hs hc hB hF hn he hk.1
    hq hq' ho hl hg hu hz (c := c) (m := m) (P := P) (v := v) (w := w)
    ht ht' hf hA hA' hcrit.1 hcmp (fun D hd hD H H' hH =>
      Mesh.Quotient.Ordinary.pass hs hr hB hF hn he ho (by omega) hu hz hw hP hk hk'
        hp ht hd hf hA hA' hD hH (c := c) (g := g) (m := m) hh hcrit hv hlim)
  obtain ⟨_,h₁,h₂⟩ := (hwin.and (hscalar f' hsupp V hV)).exists
  have heq : r = ∫ φ, Real.exp (φ f') ∂ν := Complex.ofReal_injective (tendsto_nhds_unique h₁ h₂)
  rwa [heq] at hr'

end
end ConformalQFT.Lattice.Bridge
