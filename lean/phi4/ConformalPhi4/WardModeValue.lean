import ConformalPhi4.WardModeCenter

/-! Common value and gradient coordinates of all central fine polymers. -/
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

def valAt (L : ℕ) (e : ℝ) (φ : Field σ hσ ({up (L := L) Δ₀} : Finset Blk)) : ℂ :=
  ((L:ℝ)^(-scalingDimension e) *
    fieldTrace φ (Wick.anchor (up (L := L) Δ₀)) (zeroIndex 2) 0 : ℝ)

def gradAt (L : ℕ) (e : ℝ) (φ : Field σ hσ ({up (L := L) Δ₀} : Finset Blk)) (i : Fin 3) : ℂ :=
  ((L:ℝ)^(-scalingDimension e) * (L:ℝ)⁻¹ *
    fieldTrace φ (Wick.anchor (up (L := L) Δ₀)) (first i) 0 : ℝ)

def firstCoef (f V : Field σ hσ X → ℂ) :=
  Complex.exp (V 0) * fderiv ℝ f 0 (Spatial.one σ hσ X)

variable (hu : ∀ a ∈ X, up (L := L) a ∈ ({up (L := L) Δ₀} : Finset Blk)) (hy : Δ₀ ∈ X) (φ : Field σ hσ ({up (L := L) Δ₀} : Finset Blk))

theorem read_center :
    read ⟨Δ₀,hy⟩ origin_cube (zeroIndex 2) (shrinkField ho (scalingDimension e) hu φ) =
      valAt L e φ := by
  change (fieldTrace (shrinkField ho (scalingDimension e) hu φ) ⟨Δ₀,hy⟩ (zeroIndex 2) 0 : ℂ) = _
  rw [shrink_value ho hu _ φ ⟨Δ₀,hy⟩ origin_cube,smul_zero]
  rfl

theorem read_slope (i : Fin 3) :
    read ⟨Δ₀,hy⟩ origin_cube (first i) (shrinkField ho (scalingDimension e) hu φ) =
      gradAt L e φ i := by
  change (fieldTrace (shrinkField ho (scalingDimension e) hu φ) ⟨Δ₀,hy⟩ (first i) 0 : ℂ) = _
  rw [shrink_grad ho hu _ φ ⟨Δ₀,hy⟩ origin_cube i,smul_zero]
  rfl

include hl in
lemma odd_removed (hx : X ∈ sm L Δ₀) :
    removed ho e D g m (oddPolynomial L e D μ g m Δ₀ 0 origin_cube true w) ({up (L := L) Δ₀} : Finset Blk) X φ =
      (firstCoef ((fX) X) ((vX) X) * valAt L e φ +
        ∑ i, Mirror.linearCoef 0 ((fX) X) ((vX) X) i * gradAt L e φ i) *
        Complex.exp (-coarse L e D g m φ) := by
  obtain ⟨_,h8,hy⟩ := (mem_sm_iff ho.pos).mp hx
  let h := center_up ho hl hx
  rw [removed,if_pos h8,dif_pos h,oddPolynomial,dif_pos hy]
  simp only [if_true,affine,point,linear,map_add,map_smul,map_sum,Complex.real_smul,mul_add,mul_sum]
  refine congrArg (fun c : ℂ => c * Complex.exp (-coarse L e D g m φ)) (congrArg₂ (· + ·) ?_ (sum_congr rfl (fun i _ => ?_)))
  · rw [firstCoef,← read_center ho e h hy φ]
    unfold read
    ring
  · rw [Mirror.linearCoef,← read_slope ho e h hy φ i]
    unfold read
    ring

def lastCoef (v f : Field σ hσ X → ℂ) :=
  if h : Δ₀ ∈ X then fourthCoef (afterTwo ⟨Δ₀,h⟩ origin_cube f v) v else 0

include hl in
lemma even_removed (hx : X ∈ sm L Δ₀) :
    let f := (fX) X
    let V := (vX) X
    let u := residual f V
    let v := valAt L e φ
    removed ho e D g m (evenPolynomial L e D μ g m Δ₀ 0 origin_cube w) ({up (L := L) Δ₀} : Finset Blk) X φ =
      (matchZero f V + (secondCoef u V * v^2 +
        ∑ i, crossCoef 0 u V i * v * gradAt L e φ i) + lastCoef V f * v^4) *
        Complex.exp (-coarse L e D g m φ) := by
  obtain ⟨_,h8,hy⟩ := (mem_sm_iff ho.pos).mp hx
  let h := center_up ho hl hx
  simp only [removed,if_pos h8,dif_pos h,evenPolynomial,dif_pos hy,evenPoly,quadratic,quartic,
    lastCoef,read_center ho e h hy φ,read_slope ho e h hy φ]

end
end ConformalPhi4.BMS.Projection
