import ConformalQFT.Spacetime
import ConformalQFT.RadialSpace
import ConformalQFT.EuclideanAxioms
import ConformalQFT.WightmanLocality

/-! Wightman reconstruction in 2+1 dimensions.

The reflected Hilbert space of bounded words supplies the translation
semigroup and its joint spectrum. Holomorphic slab products yield
point vectors by removing the truncation and the smoothing. Their
tempered boundary values generate the cyclic space used below. The
local projective action on point vectors integrates along based paths;
the first radial gap gives vacuum uniqueness by spatial clustering. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime
open Wick

theorem reconstruct {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hd : Δ ∈ Icc (7/10:ℝ) (3/4)) (hi : IsScaleInvariantField Δ ν)
    (hc : HasPointwiseCorrelations ν S) (hconf : GloballyConformal Δ S)
    (hb : NearestNeighborBound Δ S) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hp : ReflectionPositive ν) (ho : OS ν S) (hg : Radial.Spectrum Δ S) :
    Reconstruction Δ S := by
  have hΔ : Δ ∈ Ioo (1/50:ℝ) 1 := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  obtain ⟨H,hH,hI,hC,V,hV⟩ := words_exist hi hp
  obtain ⟨U,hU,hcov⟩ := Projective.covering_action hi hc hV he hΔ.2.le hconf
  exact ⟨cyclic V,inferInstance,inferInstance,cyclic_complete V,field V,U,
    scalar_field hi hc hV he hΔ.2.le,field_rotation hi hc hV he hΔ.2.le ho.2.2.2.1,hU,
    translation_spectrum hi hc hV he hΔ hb hg hcov,hcov⟩

end ConformalQFT.Spacetime
