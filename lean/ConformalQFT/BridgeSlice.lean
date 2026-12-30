import ConformalQFT.BridgePeriod
import ConformalQFT.TwistedLimitLayer
import ConformalPhi4.UV.Prefix.Expansion

/-! One continuum step with possibly different incoming and outgoing
covariances. The parameter space is that of the reference dynamics. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Slice bare pinnedExtract down Activities inNoise Lift liftedRegion observe
  Mode lower rep)
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ}

def onSite (c : ℝ) (φ : Sm) : Volume.Site a → ℂ :=
  bare (A.S.rg.gbar + y.1) y.2.1 c φ

def portion (a : ℕ) (φ : Sm) : Slice a P.L :=
  let v := onSite A y ((P.L:ℝ)^(-(2*dim ε))*J.D.cov.Cp 0) (down P.L ε φ)
  let p := fun i ζ => onSite A y (J.D.cov.C 0) (down P.L ε φ + ζ) i - v i
  let z := stepF₀ P.L ε J.D.cov J.M.P (A.S.rg.input y)
  let f := fun W x => stepF₁ P.L ε J.D.cov J.M.P (A.S.rg.input y) W x
    (restrictSmooth 6 (by decide) {x} φ)
  ⟨v,p,pinnedExtract z,pinnedExtract f⟩

def update [NeZero a] [NeZero P.L] (γ : Measure Sm) (K : Activities (a*P.L)) : Activities a :=
  fun X φ => (portion A J y a φ).output γ (inNoise (L := P.L) ε φ K) X

def work (c : E3 → ℝ) (X : Finset Blk) (φ : Sm) :=
  stepInputK P.L 0 c (A.S.rg.input y) X (restrictSmooth 6 (by decide) X φ)

def Aligned (c : E3 → ℝ) (K : Activities a) :=
  ∀ (X : Finset (Volume.Site a)) (f : Volume.Site a → Volume.Grid), Lift X f →
    ∀ φ ∈ DCutoff.periodicSet a, K X φ = work A y c (X.image (Volume.block 0 ∘ f)) φ

def Lifts (a : ℕ) (γ : Measure Sm) :=
  ∀ (X : Finset (Volume.Site a)) (f : Volume.Site a → Volume.Grid), Lift X f →
    γ.map (observe (liftedRegion P.L X f)) = J.M.P.map (observe (liftedRegion P.L X f))

def Integrals (a : ℕ) [NeZero a] [NeZero P.L] (γ : Measure Sm) (κ κ' : ℝ) :=
  ∀ (r : Mode) (ψ : Sm) (X : Finset (Volume.Site (a*P.L))),
    let α := fluctuationStrength P.L ε κ'
    let f := fun ζ => ∏ x ∈ X, r.reg 6 κ α ψ ζ (lower P.L rep x)
    Integrable f γ ∧ (∫ ζ, f ζ ∂γ) ≤ 2 ^ X.card * ∏ x ∈ X, r.cost 6 κ ψ (lower P.L rep x)

end
end ConformalQFT.Lattice.Bridge
