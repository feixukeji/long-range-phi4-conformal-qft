import ConformalPhi4.WardEvenCoefficients

/-! The entire polynomial jet is bounded by the corresponding power
of the rescaled field size, with the same coefficients at both radii. -/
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

def JetBound (h : ℝ) (φ : VX) (f : VX → ℂ) (b : ℝ≥0∞) : Prop :=
  Regular f ∧ fieldJet h f φ ≤ b

variable {φ : Field σ hσ X} {a b : ℝ≥0∞} {n : ℕ}

lemma JetBound.add (hf : JetBound h φ f a) (hg : JetBound h φ V b) :
    JetBound h φ (fun v => f v + V v) (a+b) := by
  refine ⟨hf.1.add hg.1,le_trans ?_ (add_le_add hf.2 hg.2)⟩
  obtain ⟨K,rfl⟩ := hf.1
  obtain ⟨J,rfl⟩ := hg.1
  exact fieldJet_add_le K J h φ

lemma JetBound.mul (hf : JetBound h φ f a) (hg : JetBound h φ V b) (hh : 0 ≤ h) :
    JetBound h φ (fun v => f v * V v) (a*b) :=
  ⟨hf.1.mul hg.1,(fieldJet_mul_le hf.1 hg.1 hh φ).trans (mul_le_mul hf.2 hg.2 zero_le zero_le)⟩

def size (h : ℝ) (φ : VX) := ENNReal.ofReal (directionNorm σ hσ X φ / h + 1)
def Budget (h : ℝ) (n : ℕ) (f : VX → ℂ) (b : ℝ≥0∞) : Prop :=
  ∀ φ, fieldJet h f φ ≤ size h φ ^ n * b

lemma Budget.zero (hf : Budget h n f b) : zeroFieldNorm h f ≤ b := by
  simpa [zeroFieldNorm,size] using hf 0

include B in
lemma read_bound (hh : 0 < h) (φ : VX) (a : Low) :
    JetBound h φ (read x hz a) (size h φ * ENNReal.ofReal h) := by
  let T := Complex.ofRealCLM.comp (evaluation x hz B a)
  have he (v : VX) : ‖T v‖ ≤ directionNorm σ hσ X v := by
    change ‖(fieldTrace v x a z : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact trace_le_direction v x a hz
  have hT : LinearBudget h T (ENNReal.ofReal h) := by
    intro v u _ hv
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ((he v).trans hv)) zero_le
  refine ⟨read_regular x hz B a,(hT.jet φ).trans ?_⟩
  rw [size,← ENNReal.ofReal_mul' hh.le,add_mul,div_mul_cancel₀ _ hh.ne',one_mul,
    ENNReal.ofReal_add (apply_nonneg _ _) hh.le]
  exact add_le_add (ENNReal.ofReal_le_ofReal (he φ)) le_rfl

lemma JetBound.monomial (hh : 0 < h) {c : ℂ} (hc : CoefBound h n c b)
    (hf : JetBound h φ f ((size h φ * ENNReal.ofReal h)^n)) :
    JetBound h φ (fun v => c * f v) (size h φ ^ n * (coefPrice n * b)) := by
  have hc' : JetBound h φ (fun _ => c) (ENNReal.ofReal ‖c‖) :=
    ⟨Regular.const _,fieldJet_const_le φ h _⟩
  refine ⟨(hc'.mul hf hh.le).1,(hc'.mul hf hh.le).2.trans ?_⟩
  unfold CoefBound at hc
  rw [ENNReal.ofReal_pow hh.le] at hc
  rw [mul_pow,mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc zero_le

def quadPrice : ℝ≥0∞ := 4 * coefPrice 2

include B in
theorem quadratic_budget (ho : Odd L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
    (hh : 0 < h) (hf : zeroFieldNorm h f ≤ b) (hi : ‖Complex.exp (V 0)‖ ≤ 2^8) :
    Budget h 2 (quadratic x hz f V) (quadPrice*b) := by
  intro φ
  let a := read x hz (hσ := hσ) (zeroIndex 2)
  have hr := read_bound x hz B hh φ (zeroIndex 2)
  let q := size h φ ^ 2 * (coefPrice 2 * b)
  have h₀ : JetBound h φ (fun v => secondCoef f V * (a v)^2) q := by
    refine JetBound.monomial hh (second_bound hh.le hf hi) ?_
    simp only [pow_two]
    exact hr.mul hr hh.le
  have h₁ (j : Fin 3) : JetBound h φ
      (fun v => crossCoef z f V j * a v * read x hz (first j) v) q := by
    simp only [mul_assoc]
    refine JetBound.monomial hh (cross_bound x hz ho hx h8 hh.le hf hi j) ?_
    rw [pow_two]
    exact hr.mul (read_bound x hz B hh φ (first j)) hh.le
  have he : q + (q + q + q) = size h φ ^ 2 * (quadPrice * b) := by
    unfold q quadPrice; ring
  rw [← he]
  unfold quadratic
  simp only [Fin.sum_univ_three]
  exact (h₀.add (((h₁ 0).add (h₁ 1)).add (h₁ 2))).2

include B in
theorem quartic_budget (hh : 0 < h) (hf : zeroFieldNorm h f ≤ b)
    (hi : ‖Complex.exp (V 0)‖ ≤ 2^8) :
    Budget h 4 (quartic x hz f V) (coefPrice 4*b) := by
  intro φ
  have hr := read_bound x hz B hh φ (zeroIndex 2)
  have h₂ := hr.mul hr hh.le
  have ht : JetBound h φ (fun v => read x hz (zeroIndex 2) v^4)
      ((size h φ * ENNReal.ofReal h)^4) := by
    simp only [show 4 = 2*2 from rfl,pow_mul,pow_two]
    exact h₂.mul h₂ hh.le
  exact (JetBound.monomial hh (fourth_bound hh.le hf hi) ht).2

end
end ConformalPhi4.BMS.Projection
