import ConformalPhi4.WardModeCoordinates

/-! Bounds on the raw monomial coefficients at an arbitrary positive radius. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open FSp
variable {f V : Field σ hσ X → ℂ} {b : ℝ≥0∞}

def rawPrice : ℝ≥0∞ :=
  2^8 + coefPrice 1 + coefPrice 2 * matchCost +
    coefPrice 4 * ((1 + 2^8 * quadPrice) * matchCost)

lemma rawPrice_fin : rawPrice ≠ ⊤ := by
  unfold rawPrice quadPrice coefPrice matchCost
  finiteness

structure Raw (h : ℝ) (f V : Field σ hσ X → ℂ) (b : ℝ≥0∞) : Prop where
  scalar : ENNReal.ofReal ‖matchZero f V‖ ≤ b
  linear : ENNReal.ofReal h * ENNReal.ofReal ‖firstCoef f V‖ ≤ b
  square : ENNReal.ofReal (h^2) * ENNReal.ofReal ‖secondCoef (residual f V) V‖ ≤ b
  fourth : ENNReal.ofReal (h^4) * ENNReal.ofReal ‖lastCoef V f‖ ≤ b

lemma slope_bound (hh : 0 ≤ h) (hf : zeroFieldNorm h f ≤ b)
    (hi : ‖Complex.exp (V 0)‖ ≤ 2^8) : CoefBound h 1 (firstCoef f V) b := by
  have hm := coefficient_bound hh hf hi (by decide : 1 ≤ 9)
    (fun _ => Spatial.one σ hσ X) (fun _ => dir_one) (a := 1) (by simp)
  rw [div_one,iteratedFDeriv_one_apply,mul_comm] at hm
  exact hm

theorem raw_coefficients (ho : Odd L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hy : Δ₀ ∈ X)
    (B : TraceBound σ hσ X) (hh : 0 < h) (hf : Regular f) (hv : Regular V)
    (hi : ‖Complex.exp (V 0)‖ ≤ 2^X.card)
    (he : zeroFieldNorm h (fun x => Complex.exp (-V x)) ≤ 2^X.card)
    (hzero : zeroFieldNorm h f ≤ 2^X.card * b) :
    Raw h f V (rawPrice * (2^X.card * b)) := by
  let x : X := ⟨Δ₀,hy⟩
  let r := (2:ℝ≥0∞)^X.card * b
  have hi' := hi.trans (pow_le_pow_right₀ one_le_two h8)
  have h₀ : ENNReal.ofReal ‖matchZero f V‖ ≤ 2^8 * r :=
    (value_match _ hi hzero).trans ((mul_comm r _).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h8) zero_le))
  have h₁ := slope_bound hh.le hzero hi'
  unfold CoefBound at h₁
  rw [pow_one] at h₁
  have hres : zeroFieldNorm h (residual f V) ≤ matchCost * r := by
    have hm := residual_jet hf hv hh.le hi h8 hzero (q := 1) le_rfl (φ := 0)
      (by rw [mul_one]; exact hzero) he
    rw [mul_one] at hm
    exact hm
  have h₂ := second_bound hh.le hres hi'
  have hq := quadratic_budget x origin_cube B ho hx h8 hh hres hi'
  have hr : zeroFieldNorm h (afterTwo x origin_cube f V) ≤
      (1 + 2^8 * quadPrice) * (matchCost*r) := by
    have hs := quadratic_regular (f := residual f V) (V := V) x origin_cube B
    refine (Joint.jet_sub (residual_regular hf hv) (hs.mul hv.neg.exp) h 0).trans
      ((add_le_add hres ((fieldJet_mul_le hs hv.neg.exp hh.le 0).trans
        (mul_le_mul hq.zero he zero_le zero_le))).trans ?_)
    rw [add_mul,one_mul,mul_assoc _ quadPrice,mul_comm (quadPrice * _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) h8) zero_le)
  have h₄ := fourth_bound hh.le hr hi'
  unfold CoefBound at h₂ h₄
  rw [← mul_assoc] at h₂
  rw [← mul_assoc _ matchCost r,← mul_assoc] at h₄
  have hp : (2:ℝ≥0∞)^8 ≤ rawPrice ∧ coefPrice 1 ≤ rawPrice ∧
      coefPrice 2 * matchCost ≤ rawPrice ∧
      coefPrice 4 * ((1 + 2^8 * quadPrice) * matchCost) ≤ rawPrice := by
    unfold rawPrice
    exact ⟨le_self_add.trans (le_self_add.trans le_self_add),
      le_add_self.trans (le_self_add.trans le_self_add),le_add_self.trans le_self_add,le_add_self⟩
  refine ⟨h₀.trans (mul_le_mul_of_nonneg_right hp.1 zero_le),
    h₁.trans (mul_le_mul_of_nonneg_right hp.2.1 zero_le),
    h₂.trans (mul_le_mul_of_nonneg_right hp.2.2.1 zero_le),?_⟩
  rw [lastCoef,dif_pos hy]
  exact h₄.trans (mul_le_mul_of_nonneg_right hp.2.2.2 zero_le)

end
end ConformalPhi4.BMS.Projection
