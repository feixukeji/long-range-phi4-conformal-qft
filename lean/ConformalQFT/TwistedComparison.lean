import ConformalQFT.TwistedOrdinary
import ConformalQFT.TwistedRead

/-! Estimates needed to compare a finite Laplace transform with the
running scalar. The period threshold may depend on the number of steps.
The error and the bounds on the remaining mark are uniform in the
starting mesh, source and translation within the displayed bounds. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap
noncomputable section

def Comparison {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] {q : ℕ} [NeZero q] (hq : Odd q) (g m : ℝ) : Prop :=
  (∀ k : ℕ, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a → ∀ φ, twistedField a φ →
    (early S g m (a*S.L^k) k φ : ℂ) = scalar S g m k a * gas hs S g m k ha φ) ∧
  ∀ D : Finset Blk, IsPoly S.L 0 D → ∀ M ≥ (0:ℝ), ∀ C > (0:ℝ),
  ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ i : ℕ,
  ∃ b ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ {j}, Atomic D j M →
  ∀ H : Sm, ∀ hH : Volume.Confined D H, largeReg (2*S.κ) (restrictSmooth 6 (by decide) D H) ≤ C →
  let ha := side_odd hq S.odd n
  let p := march hs S g m k D j (wrapped hH) i ha
  let ha' := side_odd hq S.odd (i+n)
  End.size (2*S.κ) b p.2 ∧
    ∀ r, reads (remainderLaw hs S hq k (i+n)) (gas hs S g m k ha')
      (dressed hs S g m k ha' j (wrapped hH (side q S.L (i+n)))) r → ‖r-p.1‖ ≤ E i

end
end ConformalQFT.Lattice.Mesh.Quotient
