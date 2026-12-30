import ConformalQFT.ShellLaw
import ConformalPhi4.Volume.B1

/-! Periodic Gaussian measures for arbitrary smooth finite-range
fluctuation kernels. Variables are in fine block coordinates. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
noncomputable section

def Periodic (Γ : Sm) (r : ℝ) (γ : Measure Sm) : Prop :=
  IsProbabilityMeasure γ ∧ IsGaussianProcess (fun x φ => DCutoff.eval φ x) γ ∧
  (∀ x, ∫ φ, DCutoff.eval φ x ∂γ = 0) ∧
  (∀ x y, ∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ =
    ∑' z : Volume.Grid, DCutoff.eval Γ (x-y + DCutoff.shift r z)) ∧
  ∀ᵐ φ ∂γ, φ ∈ DCutoff.periodicSet r

end
end ConformalQFT.Lattice.Bridge
