import ConformalQFT.BridgePeriod
import ConformalPhi4.Volume.FrontTilt

/-! A band records only its two endpoint covariances. The incoming
kernel is in fine units, the other in coarse units. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section

def bandOf (L : ℕ) (ε : ℝ) (n : ℕ) (C D : Sm) :=
  C - scl (((L:ℝ)^n)^(-(2*dim ε))) ((L:ℝ)^n)⁻¹ D

def scaleBy (L : ℕ) (ε : ℝ) (n : ℕ) : Module.End ℝ Sm :=
  scl (((L:ℝ)^n)^(-dim ε)) ((L:ℝ)^n)⁻¹

def combine (L : ℕ) (ε : ℝ) (n : ℕ) (γ μ : Measure Sm) :=
  (μ.prod γ).map (fun p => scaleBy L ε n p.1 + p.2)

def shiftBy (L : ℕ) (ε : ℝ) (n : ℕ) (C D : Sm) (f : Test) (x : R3) :=
  ∫ y, f y * (((L:ℝ)^n)^(2*dim ε) * DCutoff.eval C (((L:ℝ)^n) • (x-y)) -
    DCutoff.eval D (x-y))

def sourceAt (L : ℕ) (ε : ℝ) (n : ℕ) (f : Test) :=
  FluctuationLaw.smearSource (Volume.bareSource ((L:ℝ)^n) (dim ε) f)

end
end ConformalQFT.Lattice.Bridge
