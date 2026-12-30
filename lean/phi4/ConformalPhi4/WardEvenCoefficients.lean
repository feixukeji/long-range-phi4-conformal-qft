import ConformalPhi4.WardEvenPolynomial

/-! Normalized even coefficients. The cost before dilation is independent of L. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos)
  {f V : Field σ hσ X → ℂ} (B : TraceBound σ hσ X)
local notation "oX" => Spatial.one σ hσ X
local notation "aX" => axis σ hσ X z
local notation "VX" => Field σ hσ X
variable {b : ℝ≥0∞} {n : ℕ}

def coefPrice (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (n.factorial * (15:ℝ)^n * 2^8)

def CoefBound (h : ℝ) (n : ℕ) (c : ℂ) (b : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (h^n) * ENNReal.ofReal ‖c‖ ≤ coefPrice n * b

theorem coefficient_bound (_hh : 0 ≤ h) (hf : zeroFieldNorm h f ≤ b)
    (hi : ‖Complex.exp (V 0)‖ ≤ 2^8) (hn : n ≤ 9) (v : Fin n → VX)
    (hu : ∀ i, directionNorm σ hσ X (v i) ≤ 15)
    {a : ℂ} (ha : 1 ≤ ‖a‖) :
    CoefBound h n (iteratedFDeriv ℝ n f 0 v * Complex.exp (V 0) / a) b := by
  have hs := sharp_scale (directionNorm σ hσ X) (iteratedFDeriv ℝ n f 0)
    (r := fun _ => 15) (fun _ => by norm_num) v hu
  simp only [prod_const,card_univ,Fintype.card_fin] at hs
  have hj := single_le_sum (f := fun j => ENNReal.ofReal (h^j/j.factorial) *
    sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j f 0)) (fun _ _ => zero_le)
    (show n ∈ range 10 by rw [mem_range]; omega)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos n)
  have h₁ : h^n = n.factorial * (h^n/n.factorial) := (mul_div_cancel₀ _ hp.ne').symm
  unfold CoefBound coefPrice
  rw [norm_div]
  refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (div_le_self (norm_nonneg _) ha)) zero_le).trans ?_
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hs (ENNReal.ofReal_le_ofReal hi)
    zero_le zero_le) zero_le).trans ?_
  rw [h₁,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ n.factorial * 15^n),
    ENNReal.ofReal_mul hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hj.trans hf) zero_le)
  exact le_of_eq (by ac_rfl)

lemma dir_one : directionNorm σ hσ X oX ≤ 15 := one_bound.trans (by norm_num)

lemma second_bound (hh : 0 ≤ h) (hf : zeroFieldNorm h f ≤ b)
    (hi : ‖Complex.exp (V 0)‖ ≤ 2^8) : CoefBound h 2 (secondCoef f V) b :=
  coefficient_bound hh hf hi (by decide) (fun _ => oX) (fun _ => dir_one) (by norm_num)

include hz in
lemma cross_bound (ho : Odd L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
    (hh : 0 ≤ h) (hf : zeroFieldNorm h f ≤ b) (hi : ‖Complex.exp (V 0)‖ ≤ 2^8)
    (j : Fin 3) : CoefBound h 2 (crossCoef z f V j) b := by
  have h₁ := coefficient_bound hh hf hi (by decide : 2 ≤ 9) ![oX,aX j]
    (by intro i; fin_cases i; exact dir_one; exact axis_bound x ho hx h8 hz j)
    (a := 1) (by simp)
  rw [div_one,second_apply] at h₁
  exact h₁

lemma fourth_bound (hh : 0 ≤ h) (hf : zeroFieldNorm h f ≤ b)
    (hi : ‖Complex.exp (V 0)‖ ≤ 2^8) : CoefBound h 4 (fourthCoef f V) b :=
  coefficient_bound hh hf hi (by decide) (fun _ => oX) (fun _ => dir_one) (by norm_num)

end
end ConformalPhi4.BMS.Projection
