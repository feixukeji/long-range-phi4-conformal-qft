import ConformalPhi4.WardModeValue

/-! On the central block all nonconstant projections use just the three
powers of the value, provided the input is reflection invariant. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial FSp
variable (ho : Odd L) (hl : 180 ≤ L) (P : RemainderData σ hσ) (e : ℝ) (D : Cov) (g m : ℂ)
local notation "up₀" => up (L := L) Δ₀
local notation "Z₀" => ({up₀} : Finset Blk)
variable (μ : Measure Sm) (w : ∀ X, Activity σ hσ X)
local notation "fX" => fun (X : Finset Blk) => meanMark μ (w X)
local notation "vX" => fun (X : Finset Blk) => tilde (X := X) (hσ := hσ) L e D g m

def coeff₀ (L : ℕ) (f V : RemainderData σ hσ) :=
  ∑ X ∈ sm L Δ₀, matchZero (f X) (V X)

def coeff₁ (L : ℕ) (f V : RemainderData σ hσ) :=
  ∑ X ∈ sm L Δ₀, firstCoef (f X) (V X)

def coeff₂ (L : ℕ) (f V : RemainderData σ hσ) :=
  ∑ X ∈ sm L Δ₀, secondCoef (residual (f X) (V X)) (V X)

def coeff₄ (L : ℕ) (f V : RemainderData σ hσ) :=
  ∑ X ∈ sm L Δ₀, lastCoef (V X) (f X)

def Clean (L : ℕ) (f V : RemainderData σ hσ) : Prop :=
  ∀ i : Fin 3, (∑ X ∈ sm L Δ₀, Mirror.linearCoef 0 (f X) (V X) i) = 0 ∧
    (∑ X ∈ sm L Δ₀, crossCoef 0 (residual (f X) (V X)) (V X) i) = 0

include hl in
theorem odd_center (h : Clean L (fX) (vX)) (φ : Field σ hσ Z₀) :
    row ho e D g m Δ₀ (oddPolynomial L e D μ g m Δ₀ 0 origin_cube true w) Z₀ φ =
      coeff₁ L (fX) (vX) * valAt L e φ * Complex.exp (-coarse L e D g m φ) := by
  rw [center_row ho hl]
  refine (sum_congr rfl (fun X hx => odd_removed ho hl e D g m μ w φ hx)).trans ?_
  rw [← sum_mul,sum_add_distrib,← sum_mul,sum_comm]
  have he (i : Fin 3) := (h i).1
  simp_rw [← sum_mul,he,zero_mul,sum_const_zero,add_zero]
  rfl

include hl in
theorem even_center (h : Clean L (fX) (vX)) (φ : Field σ hσ Z₀) :
    let v := valAt L e φ
    row ho e D g m Δ₀ (evenPolynomial L e D μ g m Δ₀ 0 origin_cube w) Z₀ φ =
      (coeff₀ L (fX) (vX) + coeff₂ L (fX) (vX) * v^2 + coeff₄ L (fX) (vX) * v^4) *
        Complex.exp (-coarse L e D g m φ) := by
  intro v
  rw [center_row ho hl]
  refine (sum_congr rfl (fun X hx => even_removed ho hl e D g m μ w φ hx)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,sum_comm]
  have he (i : Fin 3) := (h i).2
  simp_rw [← sum_mul,he,zero_mul,sum_const_zero,add_zero]
  rfl

end
end ConformalPhi4.BMS.Projection
