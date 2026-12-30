import ConformalQFT.TwistedFamilies
import ConformalQFT.TwistRoot

/-! The response prior to extraction. Source weights stay inside the
fluctuation integral, including in the singleton term. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities parent down)
open scoped SchwartzMap
noncomputable section
local instance (priority := high) responseEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L]
    (g m : ℝ) (k : ℕ) {a : ℕ} [NeZero a] (ha : Odd a)

def ordinary (X : Finset (Volume.Site a)) (φ : Sm) :=
  (slice S g m k a φ).integrated (shell hs S k ha) (background hs S g m k ha φ) X

def response (j : Sm → ℂ) (W : Activities (a*S.L)) (X : Finset (Volume.Site a)) (φ : Sm) :=
  (slice S g m k a φ).integrated (shell hs S k ha)
    (background hs S g m k ha φ + insertNoise S.L S.ε φ j W) X - ordinary hs S g m k ha X φ

def direct (j : Sm → ℂ) (W : Activities (a*S.L)) : Activities a :=
  fun X φ => ∑ Y ∈ (univ : Finset (Finset (Volume.Site (a*S.L)))).filter
      (fun Y => Y.image (parent a S.L) = X),
    (∫ ζ, j ζ * W Y (down S.L S.ε φ + ζ) ∂shell hs S k ha) *
      ∏ i ∈ Volume.children S.L X \ Y, (slice S g m k a φ).v i

lemma direct_one (W : Activities (a*S.L)) :
    direct hs S g m k ha 1 W = principal hs S g m k ha W := by
  funext X φ
  simp only [direct,principal,Pi.one_apply,one_mul]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
