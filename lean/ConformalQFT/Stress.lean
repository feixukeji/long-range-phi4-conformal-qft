import ConformalQFT.Flux
import ConformalQFT.StressRotations
import ConformalQFT.Euclidean

namespace ConformalQFT.Stress
open MeasureTheory ConformalPhi4

/-- Section 3.6. It suffices to impose the scalar-pair projection of
reflection positivity and test the translation identity on spheres. -/
theorem exclusion {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hd : 0 < Δ) (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hn : NonGaussian ν) (hs : Radial.Spectrum Δ S) : Excluded Δ S := by
  obtain ⟨c,hc',h₂⟩ := two_point hi hc hn
  rintro ⟨T,hT,hp,hw⟩
  exact flux_contradiction hd hc' h₂ hw (averaged_zero hs hT hp)

end ConformalQFT.Stress
