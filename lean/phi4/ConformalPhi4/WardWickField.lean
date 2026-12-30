import ConformalPhi4.WardWickAverage
import ConformalPhi4.WardEvenStability

/-! Wick insertions on the Sobolev trace space. The error after changing
the ordering is exactly the polynomial times the local P factor. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open Projection Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (j : Power)
  (B : TraceBound σ hσ X) {Z : Finset Blk} (ho : Odd L)
  (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
local notation "VX" => Field σ hσ X

def evaluate (x : X) (z : E3) (φ : VX) := fieldTrace φ x (zeroIndex 2) z

def poly (x : X) (z : E3) (j : Power) (c : ℝ) (φ : VX) : ℂ := j.poly c (evaluate x z φ)

def mark (x : X) (z : E3) (j : Power) (g m : ℂ) (c : ℝ) (φ : VX) :=
  poly x z j c φ * Complex.exp (-potential Set.univ g m c φ)

lemma eval_add (ζ : Sm) (φ : VX) (hz : z ∈ cube x.val.pos) :
    evaluate x z (restrictSmooth σ hσ X ζ + φ) = (ζ : E3 → ℝ) z + evaluate x z φ := by
  rw [evaluate,trace_sum _ _ _ _ hz,trace_restrictSmooth _ _ _ hz,
    show (zeroIndex 2).val = 0 from rfl,pa_zero]
  rfl

include hz B in
theorem regular (c : ℝ) : Regular (poly (hσ := hσ) x z j c) := by
  have hr := read_regular x hz B (zeroIndex 2)
  have h₂ := hr.mul hr
  cases j with
  | linear => exact hr
  | square =>
    unfold poly
    simp only [Power.poly,wick2,Complex.ofReal_sub,Complex.ofReal_mul,pow_two]
    exact h₂.sub (Regular.const _)
  | fourth =>
    unfold poly
    simp only [Power.poly,wick4,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      show 4 = 2*2 from rfl,pow_mul,pow_two]
    exact ((h₂.mul h₂).sub ((Regular.const _).mul h₂)).add (Regular.const _)

include hz B in
theorem mark_regular (g m : ℂ) (c : ℝ) : Regular (mark (hσ := hσ) x z j g m c) :=
  (regular x hz j B c).mul (B.potential_regular MeasurableSet.univ _ _ _).neg.exp

include hz in
theorem poly_mean (M : FluctuationLaw D) (φ : VX) :
    let f := fun ζ => poly x z j ((D.C : E3 → ℝ) 0) (restrictSmooth σ hσ X ζ + φ)
    Integrable f M.P ∧ (∫ ζ, f ζ ∂M.P) = poly x z j (ctAt L e D.cov) φ := by
  obtain ⟨hi,hm⟩ := mean M z j (evaluate x z φ)
  simp only [poly,eval_add x _ _ hz]
  exact ⟨hi.ofReal,by rw [integral_complex_ofReal,hm]⟩

include hz ho in
theorem poly_shrink (φ : Field σ hσ Z) (D : CovarianceData K₁ σ L e) :
    poly x z j (ctAt L e D.cov) (shrinkField ho (scalingDimension e) hu φ) =
      (((L:ℝ)^(-scalingDimension e))^j.degree : ℝ) *
        poly (parent hu x) ((L:ℝ)⁻¹ • z) j ((D.Cp : E3 → ℝ) 0) φ := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have he : ctAt L e D.cov = ((L:ℝ)^(-scalingDimension e))^2 * (D.Cp : E3 → ℝ) 0 := by
    rw [ctAt,← Real.rpow_mul_natCast hp.le,show -(scalingDimension e)*(↑(2:ℕ):ℝ) =
        -(2*scalingDimension e) by push_cast; ring]
  rw [poly,evaluate,shrink_value ho hu _ φ x hz,he,Power.homogeneous,Complex.ofReal_mul]
  rfl

end
end ConformalPhi4.BMS.Wick
