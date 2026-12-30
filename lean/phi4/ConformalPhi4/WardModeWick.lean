import ConformalPhi4.WardModeSum

/-! Conversion to the Wick basis uses the rescaled covariance. The
central mixed coefficients have already canceled on the full fibre. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial FSp
variable {K₁ K₀ Kv CL A κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  (ho : Odd L) (hl : 180 ≤ L) (g m : ℂ) (w : ∀ X, Activity σ hσ X)
  (hw : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (hs : ∀ i, Mirror.Symmetric i (fun X => w X))
local notation "up₀" => up (L := L) Δ₀
local notation "Z₀" => ({up₀} : Finset Blk)
local notation "fX" => fun (X : Finset Blk) => meanMark M.P (w X)
local notation "vX" => fun (X : Finset Blk) => tilde (X := X) (hσ := hσ) L e D.cov g m

def constantW (L : ℕ) (b : ℝ) (f V : RemainderData σ hσ) :=
  coeff₀ L f V + (b:ℂ) * coeff₂ L f V + 3*(b:ℂ)^2 * coeff₄ L f V

def squareW (L : ℕ) (b : ℝ) (f V : RemainderData σ hσ) :=
  coeff₂ L f V + 6*(b:ℂ) * coeff₄ L f V

include ho in
lemma rescaled_cov (D : CovarianceData K₁ σ L e) :
    ctAt L e D.cov = ((L:ℝ)^(-scalingDimension e))^2 * (D.Cp : E3 → ℝ) 0 := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  rw [ctAt,← Real.rpow_mul_natCast hp.le,show -(scalingDimension e)*(↑(2:ℕ):ℝ) =
      -(2*scalingDimension e) by push_cast; ring]

include H hk ha hh ho hl hw hs in
theorem center_wick (φ : Field σ hσ Z₀) :
    let a := ctAt L e D.cov
    let W := Wick.scaled D g m (Wick.anchor up₀) 0 (hσ := hσ)
    let v := Complex.exp (-coarse L e D.cov g m φ)
    let P₁ := oddPolynomial L e D.cov M.P g m Δ₀ 0 origin_cube true w
    let P₂ := evenPolynomial L e D.cov M.P g m Δ₀ 0 origin_cube w
    row ho e D.cov g m Δ₀ P₁ Z₀ φ = coeff₁ L (fX) (vX) * W .linear φ ∧
    row ho e D.cov g m Δ₀ P₂ Z₀ φ =
      constantW L a (fX) (vX) * v + squareW L a (fX) (vX) * W .square φ +
        coeff₄ L (fX) (vX) * W .fourth φ := by
  intro a W v P₁ P₂
  have h : Clean L (fX) (vX) := fun i => Mirror.cancel H hk ha hh ho.pos w hw (hs i) g m
  unfold P₁ P₂
  rw [odd_center ho hl _ _ _ _ _ _ h,even_center ho hl _ _ _ _ _ _ h]
  dsimp only [W,v,a,constantW,squareW,Wick.scaled,Wick.poly,Wick.evaluate,Wick.Power.poly,
    Wick.Power.degree,wick2,wick4,valAt]
  rw [rescaled_cov ho D]
  push_cast
  constructor <;> ring

end
end ConformalPhi4.BMS.Projection
