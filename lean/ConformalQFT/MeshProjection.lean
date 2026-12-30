import ConformalQFT.MeshDomain
import ConformalQFT.MeshQuadratic
import ConformalPhi4.BMS.LinearJet

/-! The ordinary-power projection and the single insertion of a
remainder. Both are defined on the whole continuous Sobolev space. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

def meshPoly (M : ℕ) (a : Fin 6 → ℂ) (φ : BMS.Field σ hσ X) :=
  ∑ x : X, (∑ z ∈ sites M x.val.pos, BMS.Order.Linear.cell a x φ (point M z).ofLp) / (M:ℂ)^3

def adjustedR (M : ℕ) (P : Measure Sm) (g m : ℂ) (b : ℝ) (R : BMS.Field σ hσ X → ℂ)
    (φ : BMS.Field σ hσ X) :=
  let a := extractR P (restrictSmooth σ hσ X) R g m b
  averagedR P (restrictSmooth σ hσ X) R φ - meshPoly M a φ * Complex.exp (-meshPotential M ∅ g m b φ)

def meshLinear (M : ℕ) (ho : Odd L) (ε b : ℝ) (P : Measure Sm) (u : Input σ hσ)
    (Z : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  let d := scalingDimension ε
  let w := Step.omitted M ho d u.g u.m b φ
  let a := probes u P b
  let part := fun X : Finset Blk =>
    if hX : X.image (up (L := L)) = Z then
      (∏ x ∈ kids L Z \ X, w x) *
        averagedR P (restrictSmooth σ hσ X) (u.R X)
          (shrinkField ho d (fun _ hx => hX ▸ mem_image_of_mem _ hx) φ)
    else 0
  if IsPoly L 1 Z then
    (∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), part X) -
      (∏ x ∈ kids L Z, w x) * ∑ l : Z,
        meshExtractR M L d Z a (restrictField (singleton_subset_iff.mpr l.property) φ)
  else 0

end
end ConformalQFT.Lattice.Mesh
