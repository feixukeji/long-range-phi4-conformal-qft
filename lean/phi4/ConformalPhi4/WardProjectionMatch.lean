import ConformalPhi4.WardProjectionVacuum
import ConformalPhi4.WardLayerGas

/-! Subtraction of the constant jet at either radius with the same coefficient. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}

def matchZero (f V : Field σ hσ X → ℂ) := f 0 * Complex.exp (V 0)

def residual (f V : Field σ hσ X → ℂ) (φ : Field σ hσ X) :=
  f φ - matchZero f V * Complex.exp (-V φ)

variable {f V : Field σ hσ X → ℂ} {b : ℝ≥0∞}

lemma residual_regular (hf : Regular f) (hV : Regular V) : Regular (residual f V) :=
  hf.sub ((Regular.const _).mul hV.neg.exp)

theorem residual_vanish (hf : Regular f) (hV : Regular V) {n : ℕ}
    (hn : n = 1 ∨ n = 2 ∧ ∀ φ, f (-φ) = f φ) (he : ∀ φ, V (-φ) = V φ) :
    Vanish (residual f V) n := by
  have hs : ContDiff ℝ 9 (residual f V) := by
    obtain ⟨J,hJ⟩ := residual_regular hf hV
    rw [← hJ]; exact J.smooth
  refine vanish_of_constant hs ?_ ?_
  · rw [residual,matchZero,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one,sub_self]
  · rcases hn with h|⟨h,hf'⟩
    · exact .inl h
    · exact .inr ⟨h,fun x => by rw [residual,residual,hf',he]⟩

lemma value_match (r : ℝ) (hV : ‖Complex.exp (V 0)‖ ≤ 2^X.card)
    (hf : zeroFieldNorm r f ≤ (2:ℝ≥0∞)^X.card * b) :
    ENNReal.ofReal ‖matchZero f V‖ ≤ ((2:ℝ≥0∞)^X.card * b) * 2^X.card := by
  rw [matchZero,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  refine mul_le_mul ((value_le_zero f r).trans hf) ((ENNReal.ofReal_le_ofReal hV).trans_eq ?_)
    zero_le zero_le
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

private lemma subtract_jet {g : Field σ hσ X → ℂ} (hf : Regular f) (hg : Regular g)
    (h : ℝ) (φ : Field σ hσ X) :
    fieldJet h (fun ψ => f ψ - g ψ) φ ≤ fieldJet h f φ + fieldJet h g φ := by
  obtain ⟨K,rfl⟩ := hf
  obtain ⟨J,rfl⟩ := hg
  have h₁ := fieldJet_add_le K (J.smul (-1:ℂ)) h φ
  have h₂ := fieldJet_smul_le (-1:ℂ) J h φ
  rw [norm_neg,norm_one,ENNReal.ofReal_one,one_mul] at h₂
  simpa only [Activity.add,Activity.smul,smul_eq_mul,neg_one_mul,sub_eq_add_neg] using
    h₁.trans (add_le_add le_rfl h₂)

def matchCost : ℝ≥0∞ := 1 + 2^16
lemma finite_matchCost : matchCost ≠ ⊤ := by unfold matchCost; finiteness

theorem residual_jet (hf : Regular f) (hv : Regular V) (hh : 0 ≤ h)
    (hc : ‖Complex.exp (V 0)‖ ≤ 2^X.card) (h8 : X.card ≤ 8)
    (h₀ : zeroFieldNorm h f ≤ (2:ℝ≥0∞)^X.card * b)
    {φ : Field σ hσ X} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hF : fieldJet h f φ ≤ 2^X.card * b * q)
    (hV : fieldJet h (fun ψ => Complex.exp (-V ψ)) φ ≤ 2^X.card) :
    fieldJet h (residual f V) φ ≤ matchCost * (2^X.card * b) * q := by
  let a := matchZero f V
  have h₁ := value_match h hc h₀
  have h₂ := fieldJet_mul_le (Regular.const a) hv.neg.exp hh φ
  have h₃ := h₂.trans (mul_le_mul ((fieldJet_const_le φ h a).trans h₁) hV zero_le zero_le)
  have ht : (2:ℝ≥0∞)^X.card * 2^X.card ≤ 2^16 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hu : ((2:ℝ≥0∞)^X.card * b * 2^X.card) * 2^X.card ≤ 2^16 * (2^X.card*b) := by
    rw [mul_assoc,mul_comm (2^X.card * b)]
    exact mul_le_mul_of_nonneg_right ht zero_le
  have hp := h₃.trans hu
  refine (subtract_jet hf ((Regular.const a).mul hv.neg.exp) h φ).trans ?_
  rw [matchCost,add_mul,one_mul,add_mul]
  exact add_le_add hF (hp.trans (le_mul_of_one_le_right zero_le hq))

end
end ConformalPhi4.BMS.Projection
