import ConformalQFT.TwistedSource

/-! The single-polymer contribution to a marked step and its scalar
projection when the anchor has shrunk to the central block. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities parent reg down)
open scoped SchwartzMap
noncomputable section
local instance (priority := high) principalEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

def NineBound {a : ℕ} (h κ : ℝ) (X : Finset (Volume.Site a)) (u : Sm → ℂ) (b : ℝ) :=
  ∀ φ, twistedField a φ → ∀ f : Sm, (twistedField a f ∧
    ∀ x : Volume.Grid, Volume.reduce a x ∈ X → C2 x f ≤ h) →
    ContDiff ℝ 9 (Volume.along u φ f) ∧ JetN.Jn 9 (Volume.along u φ f) 0 ≤ b * reg κ X φ

def JetMass {a : ℕ} [NeZero a] (L : ℕ) (h κ : ℝ) (W : Activities a) (b : ℝ) :=
  ∃ w : Volume.Pol a ℝ, (∀ X, 0 ≤ w X) ∧
    (∑ X : Finset (Volume.Site a), ((L:ℝ)^5)^X.card * w X) ≤ b ∧
    ∀ X, NineBound h κ X (W X) (w X)

variable {a : ℕ} [NeZero a] {K : 𝓢(ℝ,ℝ)}

def principal (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L] (g m : ℝ)
    (k : ℕ) (ha : Odd a) (W : Activities (a*S.L)) : Activities a :=
  fun X φ => ∑ Y ∈ (univ : Finset (Finset (Volume.Site (a*S.L)))).filter
      (fun Y => Y.image (parent a S.L) = X),
    (∫ ζ, W Y (down S.L S.ε φ + ζ) ∂shell hs S k ha) *
      ∏ i ∈ Volume.children S.L X \ Y, (slice S g m k a φ).v i

def projectValue (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L]
    (k : ℕ) (ha : Odd a) (W : Activities (a*S.L)) : ℂ :=
  ∑ Y ∈ (univ : Finset (Finset (Volume.Site (a*S.L)))).filter (fun Y => Y.card ≤ 8),
    ∫ ζ, W Y ζ ∂shell hs S k ha

def principalUnit (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (a : ℕ) [NeZero a] : Activities a :=
  fun X φ => if X = {0} then (slice S g m k a φ).grouped 0 else 0

end
end ConformalQFT.Lattice.Mesh.Quotient
