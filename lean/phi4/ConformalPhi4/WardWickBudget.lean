import ConformalPhi4.WardWickField

/-! Wick monomials satisfy the rescaled jet budget at every radius. -/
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

def Power.cost (j : Power) (v h : ℝ) : ℝ≥0∞ :=
  let a := ENNReal.ofReal h
  match j with
  | .linear => a
  | .square => a^2 + ENNReal.ofReal ‖(v:ℂ)‖
  | .fourth => a^4 + ENNReal.ofReal ‖((6*v:ℝ):ℂ)‖ * a^2 +
      ENNReal.ofReal ‖((3*v^2:ℝ):ℂ)‖

lemma Power.cost_fin (v h : ℝ) : j.cost v h ≠ ⊤ := by
  cases j <;> simp only [Power.cost] <;> finiteness

lemma Power.degree_le : j.degree ≤ 9 := by cases j <;> decide

lemma degree2 {a b u : ℝ≥0∞} (hu : 1 ≤ u) :
    (u*a)^2 + b ≤ u^2 * (a^2+b) := by
  rw [mul_add,mul_pow]
  exact add_le_add le_rfl (le_mul_of_one_le_left zero_le (one_le_pow₀ hu))

lemma degree4 {a b c u : ℝ≥0∞} (hu : 1 ≤ u) :
    ((u*a)^2)^2 + b * (u*a)^2 + c ≤ u^4 * (a^4+b*a^2+c) := by
  rw [mul_add,mul_add,← pow_mul,mul_pow,mul_pow]
  refine add_le_add (add_le_add le_rfl ?_) (le_mul_of_one_le_left zero_le (one_le_pow₀ hu))
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by decide)) zero_le

include hz B in
theorem budget (v : ℝ) (hh : 0 < h) :
    Budget h j.degree (poly (hσ := hσ) x z j v) (j.cost v h) := by
  intro φ
  let T := Projection.read (hσ := hσ) x hz (zeroIndex 2)
  have hr := read_bound x hz B hh φ (zeroIndex 2)
  have h₂ := hr.mul hr hh.le
  have hu : 1 ≤ size h φ :=
    ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left (div_nonneg (apply_nonneg _ _) hh.le))
  have hb (a : ℂ) : JetBound h φ (fun _ => a) (ENNReal.ofReal ‖a‖) :=
    ⟨Regular.const _,fieldJet_const_le φ h _⟩
  cases j with
  | linear =>
    simp only [Power.degree,Power.cost,pow_one]
    exact hr.2
  | square =>
    have he : poly (hσ := hσ) x z .square v = fun ψ => T ψ * T ψ - (v:ℂ) := by
      funext ψ
      simp only [poly,Power.poly,wick2,pow_two,Complex.ofReal_sub,Complex.ofReal_mul]
      rfl
    rw [he]
    refine (Joint.jet_sub h₂.1 (hb v).1 h φ).trans
      ((add_le_add h₂.2 (hb v).2).trans ?_)
    rw [← pow_two]
    exact degree2 hu
  | fourth =>
    let a : ℂ := ((6*v:ℝ):ℂ)
    let b : ℂ := ((3*v^2:ℝ):ℂ)
    have he : poly (hσ := hσ) x z .fourth v =
        fun ψ => T ψ * T ψ * (T ψ * T ψ) - a * (T ψ * T ψ) + b := by
      funext ψ
      unfold a b
      simp only [poly,Power.poly,wick4,Complex.ofReal_add,Complex.ofReal_sub,
        show 4 = 2*2 from rfl,pow_mul,pow_two,Complex.ofReal_mul]
      rfl
    rw [he]
    have ht := h₂.mul h₂ hh.le
    have ha := (hb a).mul h₂ hh.le
    have hs : JetBound h φ (fun ψ => T ψ * T ψ * (T ψ * T ψ) - a * (T ψ * T ψ))
        (((size h φ * ENNReal.ofReal h)^2)^2 + ENNReal.ofReal ‖a‖ * (size h φ * ENNReal.ofReal h)^2) := by
      refine ⟨ht.1.sub ha.1,(Joint.jet_sub ht.1 ha.1 h φ).trans ?_⟩
      simp only [pow_two]
      exact add_le_add ht.2 ha.2
    exact (hs.add (hb b)).2.trans (degree4 hu)

end
end ConformalPhi4.BMS.Wick
