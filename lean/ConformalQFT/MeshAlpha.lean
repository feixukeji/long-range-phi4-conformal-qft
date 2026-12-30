import ConformalQFT.MeshReadout
import ConformalPhi4.BMS.Coefficients

/-! The quartic and quadratic readouts at the reference block. The quartic
term retains three extra inverse powers of the blocking factor. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped Real ENNReal

attribute [local irreducible] BMS.Order.Readout.count

theorem alpha_bounds {L : ℕ} (hl : 1 ≤ L) {ε d η R : ℝ} (he : 0 < ε) (hd : 0 < d)
    (hr : 0 < R) {a : Coefficients}
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 →
      let t := referenceRadius L ε
      let S := R * (L:ℝ)^(-5:ℝ) * d^(11/4-η)
      t^4*‖a X 0‖ ≤ S ∧ t^2*‖a X 1‖ ≤ S ∧ ‖a X 5‖ ≤ S ∧
        ∀ j : Fin 3, t^2*‖a X (j.castAdd 3 + 2)‖ ≤ S) :
    let α₄ := scalePower L (scalingDimension ε) 4 * ∑ X ∈ sm L FSp.Δ₀, a X 0
    let α₂ := scalePower L (scalingDimension ε) 2 * ∑ X ∈ sm L FSp.Δ₀, a X 1
    ‖α₄‖ ≤ BMS.Order.Readout.count * (R * (L:ℝ)^(-8:ℝ) * d^(11/4-η)) ∧
    ‖α₂‖ ≤ BMS.Order.Readout.count * (R * (L:ℝ)^(-5:ℝ) * d^(11/4-η)) ∧
    ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ R*d^(11/4-η) := by
  intro α₄ α₂
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  let t := referenceRadius L ε
  have ht : 1 ≤ t := Real.one_le_rpow hL (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h₄ : scalePower L (scalingDimension ε) 4 = (↑((L:ℝ)^ε : ℝ) : ℂ) := by
      unfold scalePower scalingDimension
      push_cast
      congr 2
      ring
    unfold α₄
    rw [h₄]
    exact BMS.Order.quartic_readout (a := fun X => a X 0) (ε := ε) (η := η) hl hr.le hd
      fun X hx h8 => (ha X hx h8).1
  · have h₂ : scalePower L (scalingDimension ε) 2 = (↑(t^2 : ℝ) : ℂ) := by
      unfold scalePower scalingDimension t referenceRadius
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 2
      push_cast
      ring
    unfold α₂
    rw [h₂, Finset.mul_sum]
    refine BMS.Order.Readout.sm_sum hl FSp.Δ₀ (by positivity) fun X hX => ?_
    obtain ⟨hx, h8, _⟩ := (mem_sm_iff hl).mp hX
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (ha X hx h8).2.1
  · intro X hx h8
    obtain ⟨h₄, h₂, h₀, hmix⟩ := ha X hx h8
    have hu : R * (L:ℝ)^(-5:ℝ) * d^(11/4-η) ≤ R*d^(11/4-η) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le
        (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))) (by positivity)
    have drop {j : ℕ} {v : ℂ} (h : t^j * ‖v‖ ≤ R * (L:ℝ)^(-5:ℝ) * d^(11/4-η)) :
        ‖v‖ ≤ R*d^(11/4-η) :=
      (le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ ht)).trans (h.trans hu)
    intro i
    fin_cases i
    · exact drop h₄
    · exact drop h₂
    · exact drop (hmix 0)
    · exact drop (hmix 1)
    · exact drop (hmix 2)
    · exact h₀.trans hu

end ConformalQFT.Lattice.Mesh
