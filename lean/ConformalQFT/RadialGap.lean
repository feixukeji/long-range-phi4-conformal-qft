import ConformalQFT.Continuum
import ConformalQFT.RadialSpace
import ConformalQFT.Gap
import ConformalQFT.RadialGapApprox

/-! §3.3. Both lower bounds on one radial Hilbert space.

`Mark.bare_carried` integrates the labels to a bounded central representative.
`Mark.read_evolved` and `Mark.read_even` bound its two responses. The latter
uses two coordinate differences on the exterior source. `Mark.polynomial_decay`
passes to polynomials and `Mark.fast_wave` removes the loss in the exponent.
The approximation by separated supports gives `Realizes.small_ball_dense`
and passes the sharp bounds to point vectors in `Mark.fast_point`. -/
namespace ConformalQFT.Radial
open MeasureTheory Set Filter Topology ConformalPhi4
open Flow.FC
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem spectrum_of_reference {D : DCutoff} {t : ℝ → ℝ} {σ : Mollifier R3}
    {M : BMS.NoiseBasis σ} {μ : ℝ → Law} {S : ℝ → Moments} {e : ℝ}
    (hs : UV.Shape D t) (hr : UV.Common D M μ) (he : e ≤ 1/5)
    (hc : Continuum (fun ε => UV.amplify (t ε) (μ ε)) S e)
    (hi : ∀ ε ∈ Ioc 0 e, Point.Invariant (UV.amplify (t ε) (μ ε)) Point.flipTest ∧
      ∀ (n : ℕ), Odd n → ∀ x ∈ Conf (Fin n) R3, S ε n x = 0) :
    ∃ e' ∈ Ioc 0 e, ∀ ε ∈ Ioc 0 e',
      ReflectionPositive (UV.amplify (t ε) (μ ε)) → Spectrum (dim ε) (S ε) := by
  obtain ⟨P,_,U,hP⟩ := hr 0
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hP.and (Limit.trial_room hs.nonzero P))
  refine ⟨min b e,⟨lt_min hb hc.1,min_le_right ..⟩,fun ε hε hp => ?_⟩
  have h₀ : ε ∈ Ioc 0 e := ⟨hε.1,hε.2.trans (min_le_right ..)⟩
  obtain ⟨⟨A,_,C,B,g,m,G,⟨d⟩⟩,ht⟩ := hb'
    (show ε ∈ Ioc 0 b from ⟨hε.1,hε.2.trans (min_le_left ..)⟩)
  obtain ⟨K,⟨p⟩⟩ := Point.paths_exist d ht
  obtain ⟨hprob,⟨hinv,_,hcorr,_,hconf⟩,_,hnear,_⟩ := hc.2.1 ε h₀
  have hΔ : 0 < dim ε := by unfold dim; linarith [h₀.2]
  have h₁ : 0 < dim ε - 1/50 := by unfold dim; linarith [h₀.2]
  have h₂ : 3 < 2 * dim ε + 2 - 2/50 := by unfold dim; linarith [h₀.2]
  have h₂' : 0 < 2 * dim ε + 2 - 2/50 := by linarith
  obtain ⟨H,hH,hI,hC,V,T,R,F,h⟩ := quantization hp hΔ hinv hcorr hnear hconf (hi ε h₀).1
  have hv (x : Tuple) (hx : Central x) : centered V x ∈ h.fast h₁ :=
    Mark.fast_point d p hcorr h hx .scalar trivial h₁
  have hw (j : Fin 3) (hj : j ≠ 0) (x : Tuple) (hx : Central x) (hn : Even x.n) :
      contrast V j x ∈ h.fast h₂' := by
    have hh := Mark.fast_point d p hcorr h hx (.spin j hj) hn h₂'
    simp only [project,h.2.2.2.1] at hh
    exact hh
  exact ⟨h₂,H,hH,hI,hC,V,T,R,F,h,fun s hs v =>
    ⟨fun h₀ => h.centered_dense h₁ hv v h₀ s hs,
      fun h₀ => h.anisotropic_dense h₂' hw v h₀ s hs⟩⟩

end
end ConformalQFT.Radial
