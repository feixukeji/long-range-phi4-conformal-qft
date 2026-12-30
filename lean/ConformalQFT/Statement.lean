import ConformalQFT.OSDefinitions
import ConformalQFT.LatticeDefinitions
import ConformalQFT.Spacetime
import ConformalQFT.StressDefinitions

/-! The three statements for one continuum family and one ε threshold. -/
open Set
namespace ConformalQFT

/-- Theorem 1.1. -/
def ReflectionStatement (ν : ℝ → Law) (e : ℝ) :=
  ∀ ε ∈ Ioc 0 e, ReflectionPositive (ν ε)

/-- Theorem 1.2. The spectral gaps are inequalities for the radial
semigroup and stress tensor exclusion is stated for the flux test. -/
def ReconstructionStatement (ν : ℝ → Law) (S : ℝ → Moments) (e : ℝ) :=
  ∀ ε ∈ Ioc 0 e, OS (ν ε) (S ε) ∧ OffDiagonalAnalytic (S ε) ∧
    Spacetime.Reconstruction (dim ε) (S ε) ∧ NoPairing (S ε) ∧
    Radial.Spectrum (dim ε) (S ε) ∧ Stress.Excluded (dim ε) (S ε)

/-- Theorem 1.3. The quartic interval is fixed before ε is chosen. -/
def LatticeStatement (ν : ℝ → Law) (e : ℝ) :=
  ∃ g₀ > (0:ℝ), ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioo 0 g₀, ∃ m, Lattice.Critical ε g m (ν ε)

def MainStatement : Prop :=
  ∃ ν S e, Continuum ν S e ∧ ReflectionStatement ν e ∧
    ReconstructionStatement ν S e ∧ LatticeStatement ν e

end ConformalQFT
