import ConformalQFT.TwistedOrdinary

/-! The ordinary continuum expression at each finite number of source
integrations. The fluctuations in the layer are in unit block coordinates. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section

def continuousLayer (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (u : StepInput 6 (by decide)) : Layer where
  P := P
  V := fun φ x => Complex.exp (-BMS.potential Set.univ u.g u.m (D.C 0)
    (restrictSmooth 6 (by decide) {x} φ))
  K := fun X φ => stepInputK L 0 D.C u X (restrictSmooth 6 (by decide) X φ)
  tilde := fun φ x => Complex.exp (-BMS.potential Set.univ u.g u.m
    ((L:ℝ)^(-(2*scalingDimension ε))*D.Cp 0) (restrictSmooth 6 (by decide) {x} φ))
  F := fun φ W x => stepF₀ L ε D P u W x +
    stepF₁ L ε D P u W x (restrictSmooth 6 (by decide) {x} φ)
  E := fun x => ∑ W ∈ sm L x, stepF₀ L ε D P u W x

def continuousRun (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (u : StepInput 6 (by decide)) (B : Finset Blk) (f : Test) (ψ : Sm) :=
  run L ε (fun _ => continuousLayer L ε D P u) B
    (FluctuationLaw.smearSource (f ∘ DCutoff.euclid)) ψ

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
