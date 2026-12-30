import ConformalQFT.BridgeIntegrals
import ConformalQFT.BridgeStep
import ConformalQFT.BridgeEnd
import ConformalQFT.TwistedReady

/-! Periodic source recursion. The mark on the coarse lattice includes
the change of Wick prescription. Its scalar is read before the change. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Pol Adj JetBd At Local Supported RootBound inNoise down parent project)
open Mesh.Quotient (center exponent error insertNoise PairData)
open Mesh.Quotient.Marks (price)
noncomputable section
local instance (priority := high) markedEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] [NeZero P.L]

def Mass (κ : ℝ) (W : Activities a) (b : ℝ) :=
  ∃ w : Pol a ℝ, (∀ X, 0 ≤ w X) ∧
    (∑ X : Finset (Volume.Site a), ((P.L:ℝ)^5)^X.card * w X) ≤ b ∧
    ∀ X, JetBd A.S.rg.h κ X (W X) (w X)

def seed (c : ℝ) (K : Activities a) (B : Finset Blk) (ψ : Sm) : Activities a :=
  fun X φ => Ins.unitA Adj X (onSite A y c (φ+ψ)) (Volume.atField K (φ+ψ)) (project a B) X

def singleUnit (c : ℝ) (a : ℕ) [NeZero a] : Activities a :=
  fun X φ => if X = {0} then onSite A y c (a := a) φ 0 else 0

def forward (γ : Measure Sm) (K : Activities (a*P.L)) (j : Sm → ℂ)
    (W : Activities (a*P.L)) : Activities a :=
  fun X φ => (portion A J y a φ).linear γ (inNoise (L := P.L) ε φ K)
    (insertNoise P.L ε φ j W) X

def principal (γ : Measure Sm) (W : Activities (a*P.L)) : Activities a :=
  fun X φ => ∑ Y ∈ (univ : Finset (Finset (Volume.Site (a*P.L)))).filter
      (fun Y => Y.image (parent a P.L) = X),
    (∫ ζ, W Y (down P.L ε φ + ζ) ∂γ) *
      ∏ i ∈ Volume.children P.L X \ Y, (portion A J y a φ).v i

def projectValue (γ : Measure Sm) (W : Activities (a*P.L)) : ℂ :=
  ∑ Y ∈ (univ : Finset (Finset (Volume.Site (a*P.L)))).filter (fun Y => Y.card ≤ 8),
    ∫ ζ, W Y ζ ∂γ

def principalUnit (a : ℕ) [NeZero a] : Activities a :=
  fun X φ => if X = {0} then (portion A J y a φ).grouped 0 else 0

def transfer (γ : Measure Sm) (K : Activities (a*P.L)) (B : Finset Blk) (j : Sm → ℝ)
    (p : PairData (a*P.L)) : PairData a :=
  let α := if B = center then projectValue (P := P) (a := a) γ p.2 else 0
  let U := seed A y (J.D.cov.C 0) K B 0
  let U' := seed A (J.flow.f y) (J.D.cov.Cp 0) (update A J y γ K) (Volume.nextRegion P.L B) 0
  (p.1 + α, (forward A J y γ K (Mesh.Quotient.exponent j) p.2 - α • U') +
    p.1 • forward A J y γ K (Mesh.Quotient.error j) U)

def Response (γ : Measure Sm) (K : Activities (a*P.L)) (T : ℝ) :=
  (Mass A P.κ (singleUnit A (J.flow.f y) (J.D.cov.Cp 0) a - principalUnit A J y a) (1/32)) ∧
  ∀ W : Activities (a*P.L), Local W → Supported W → ∀ i, At i W →
  ∀ b > (0:ℝ), Mass A (2*P.κ) W b →
    Mass A P.κ (forward A J y γ K 1 W - principal A J y γ W) (b/16) ∧
    ∀ r ≥ (0:ℝ), ∀ j : Sm → ℂ, Measurable j →
    (∃ u, Volume.CubeBound γ u ∧ ∀ ζ, ‖j ζ‖ ≤ r*u ζ) →
    Mass A P.κ (forward A J y γ K j W) (T*r*b)

end
end ConformalQFT.Lattice.Bridge
