import ConformalQFT.BridgeSlice

/-! Periodic background activities and the two terminal measurements. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported JetBd jetCost RootBound latticeBase)
open scoped ComplexConjugate
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (y : A.S.rg.Point) {a : ℕ} [NeZero a]

def RealOn (K : Activities a) :=
  ∀ X, ∀ φ ∈ DCutoff.periodicSet a, conj (K X φ) = K X φ

def Uniform (K : Activities a) :=
  let w := jetCost A.S.rg.h P.κ K
  Local K ∧ Supported K ∧ RealOn K ∧ (∀ X, JetBd A.S.rg.h P.κ X (K X) (w X)) ∧
    RootBound (latticeBase (D.center P.L ε)) w (1/54)

def gas (c : ℝ) (K : Activities a) (φ : Sm) :=
  Volume.Z (onSite A y c φ) (fun X => K X φ)

def probeChange (U : DCutoff) (t : ℝ) :=
  UV.firstOrder (A.S.rg.gbar+y.1) y.2.1 (A.J.D.cov.C 0) (UV.powerInt U 2) (UV.powerInt U 4) t

end
end ConformalQFT.Lattice.Bridge
