import ConformalQFT.BridgeMixCombine
import ConformalQFT.BridgeMixShift

/-! Composition of continuum bands and the exact Gaussian gain for a
compact source. The period threshold is independent of the choice of
the Gaussian realization and of the integrable observable. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open Volume (CompactPath wrap)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600
set_option Elab.async false

theorem Periodic.source_variance {L n : ℕ} (hl : 1 ≤ L) {ε : ℝ} {C D : Sm}
    (hc : CompactPath (bandOf L ε n C D)) {f : Test} (hf : HasCompactSupport f)
    {H : Sm} (hh : CompactPath H) (he : ∀ x, DCutoff.eval H x = shiftBy L ε n C D f x) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a] {γ : Measure Sm},
      Periodic (bandOf L ε n C D) ((a:ℝ)*((L:ℝ)^n)) γ →
      Var[Bridge.sourceAt L ε n f;γ] = ∫ x, f x * DCutoff.eval H x := by
  filter_upwards [Mix.variance_value hl ε n hf hh] with a ha _ γ h
  have hj := Volume.bareSource_BC (Mix.dilation_pos hl n) (dim ε) hf
  exact (h.smear_variance hj (Mix.source_cov hl hc hf hh he h)).trans ha

theorem Periodic.tilt {L n : ℕ} (hl : 1 ≤ L) {ε : ℝ} {C D : Sm}
    (hc : CompactPath (bandOf L ε n C D)) {f : Test} (hf : HasCompactSupport f)
    {H : Sm} (hh : CompactPath H) (he : ∀ x, DCutoff.eval H x = shiftBy L ε n C D f x) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a] {γ : Measure Sm},
      Periodic (bandOf L ε n C D) ((a:ℝ)*((L:ℝ)^n)) γ →
      Integrable (fun φ => Real.exp (Bridge.sourceAt L ε n f φ)) γ ∧
      ∀ F : Sm → ℂ, Integrable (fun ζ => (Real.exp (Bridge.sourceAt L ε n f ζ) : ℂ) * F ζ) γ →
        Integrable (fun ζ => F (ζ + scaleBy L ε n (wrap a hh))) γ ∧
        (∫ ζ, (Real.exp (Bridge.sourceAt L ε n f ζ) : ℂ) * F ζ ∂γ) =
          (Real.exp ((∫ x, f x * DCutoff.eval H x)/2) : ℂ) *
            ∫ ζ, F (ζ + scaleBy L ε n (wrap a hh)) ∂γ := by
  filter_upwards [Periodic.source_variance hl hc hf hh he] with a ha _ γ h
  have hj := Volume.bareSource_BC (Mix.dilation_pos hl n) (dim ε) hf
  rw [← ha h]
  exact h.translate_integral hj (Mix.source_cov hl hc hf hh he h)

end
end ConformalQFT.Lattice.Bridge
