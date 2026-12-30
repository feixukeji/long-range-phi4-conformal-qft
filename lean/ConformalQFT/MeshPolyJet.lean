import ConformalQFT.MeshProjection
import ConformalQFT.MeshEnvelope

/-! Bounds for the six ordinary-power terms in the mesh projection.
The field and its first derivatives use the same direction seminorm.
Each block contributes one normalized sum, even for the constant term. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Linear Spatial QEstimate
open scoped ENNReal
set_option maxHeartbeats 1400000

variable {σ M : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h S : ℝ}
local notation "V" => BMS.Field σ hσ X
local notation "q" => directionNorm σ hσ X

private lemma trace_jets (n : ℕ) (T : TraceBound σ hσ X) (hh : 0 ≤ h)
    (φ : V) (x : X) (i : Low) {y : E3} (hy : y ∈ Flow.FC.cube x.val.pos) :
    Jets q φ h n (q φ + h) (fun ψ => (fieldTrace ψ x i y : ℂ)) := by
  let F : V →ₗ[ℝ] ℝ := {
    toFun ψ := fieldTrace ψ x i y
    map_add' ψ χ := trace_sum ψ χ x i hy
    map_smul' c ψ := trace_scale c ψ x i hy }
  obtain ⟨C, _, hC⟩ := T
  let A := Complex.ofRealCLM.comp (F.mkContinuous C fun ψ =>
    (trace_le_direction ψ x i hy).trans (hC ψ))
  have ha (ψ : V) : ‖A ψ‖ ≤ q ψ := by
    change ‖(fieldTrace ψ x i y : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact trace_le_direction ψ x i hy
  exact Jets.linear A ((ha φ).trans (le_add_of_nonneg_right hh))
    (fun ψ hψ => (ha ψ).trans (hψ.trans (le_add_of_nonneg_left (apply_nonneg q φ))))

private lemma cell_jets (n : ℕ) (T : TraceBound σ hσ X) (hh : 1 ≤ h)
    {a : Fin 6 → ℂ} (ha : Coeff h S a) (φ : V) (x : X) {y : E3} (hy : y ∈ Flow.FC.cube x.val.pos) :
    Jets q φ h n (6 * ((2+2^n)^9 * S * (q φ / h + 1)^4)) (fun ψ => cell a x ψ y) := by
  let t := q φ / h + 1
  let P := (2 + 2^n : ℝ)^9
  have hp := zero_lt_one.trans_le hh
  have hq := apply_nonneg q φ
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have ht₀ := zero_lt_one.trans_le ht
  have hS := (norm_nonneg _).trans ha.2.2.1
  have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have h₃ : ((2:ℝ)^n)^3 ≤ P :=
    (pow_le_pow_right₀ hpow (by decide : 3 ≤ 9)).trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_two) _)
  have h₁ := (le_self_pow₀ hpow (by decide : 3 ≠ 0)).trans h₃
  have hP := hpow.trans h₁
  have hP₀ := zero_lt_one.trans_le hP
  have hv (i : Low) : Jets q φ h n (h*t) (fun ψ => (fieldTrace ψ x i y : ℂ)) := by
    rw [show h*t = q φ + h by unfold t; field_simp]
    exact trace_jets n T hp.le φ x i hy
  have monomial {k : ℕ} {b : ℝ} {u : ℂ} {f : V → ℂ}
      (hf : Jets q φ h n (b * (h*t)^k) f) (hb : b ≤ P) (hk : k ≤ 4)
      (hu : h^k * ‖u‖ ≤ S) : Jets q φ h n (P*S*t^4) (fun ψ => u * f ψ) := by
    refine (BMS.Order.Stability.times hf (le_refl ‖u‖)).mono ?_
    rw [mul_pow, show ‖u‖ * (b * (h^k*t^k)) = b * (h^k * ‖u‖) * t^k by ring]
    exact mul_le_mul (mul_le_mul hb hu (by positivity) hP₀.le)
      (pow_le_pow_right₀ ht hk) (by positivity) (by positivity)
  have hu := hv (zeroIndex 2)
  have h₄ := monomial (BMS.Order.Stability.pow_four hu) h₃ (by decide) ha.1
  have h₂ := monomial (BMS.Order.Stability.pow_two hu) h₁ (by decide) ha.2.1
  have hm (i : Fin 3) := by
    have hj := BMS.Order.Stability.mul hu (hv (first i))
    rw [← sq] at hj
    exact monomial hj h₁ (by decide) (ha.2.2.2 i)
  have h₀ : Jets q φ h n (P*S*t^4) (fun _ => a 5) :=
    Jets.const _ (ha.2.2.1.trans ((le_mul_of_one_le_left hS hP).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))))
  simp only [cell, extractionPolynomial, Fin.sum_univ_three, mul_assoc]
  refine (((h₄.add h₂).add (((hm 0).add (hm 1)).add (hm 2))).add h₀).mono ?_
  change _ ≤ 6 * (P * (S * t^4))
  exact le_of_eq (by ring)

theorem poly_jet (n : ℕ) (hM : Odd M) (T : TraceBound σ hσ X) (h8 : X.card ≤ 8) (hh : 1 ≤ h)
    {a : Fin 6 → ℂ} (ha : Coeff h S a) (φ : BMS.Field σ hσ X) :
    ContDiff ℝ n (meshPoly (hσ := hσ) (X := X) M a) ∧
      BMS.Order.fieldJet n h (meshPoly M a) φ ≤
        ENNReal.ofReal (BMS.Order.Linear.price n * S * (directionNorm σ hσ X φ / h + 1)^4) := by
  let A := 6 * ((2+2^n)^9 * S * (q φ / h + 1)^4)
  let f (x : X) (ψ : V) := (∑ z ∈ sites M x.val.pos, cell a x ψ (point M z).ofLp) / (M:ℂ)^3
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM.pos
  have hb (x : X) : Jets q φ h n A (f x) := by
    have hj := BMS.Order.Stability.sum_jets (sites M x.val.pos)
      (F := fun z ψ => cell a x ψ (point M z).ofLp)
      (fun z hz => cell_jets n T hh ha φ x (cb_sub_cube (point_in_cb hM x.val hz)))
    have hi : ‖((M:ℂ)^3)⁻¹‖ ≤ ((M:ℝ)^3)⁻¹ := by simp
    unfold f
    simp only [div_eq_inv_mul]
    refine (BMS.Order.Stability.times hj hi).mono ?_
    rw [Mesh.volume hM, Nat.cast_pow, inv_mul_cancel_left₀ (by positivity)]
  have htotal := BMS.Order.Stability.sum_jets Finset.univ (F := f) (fun x _ => hb x)
  rw [Finset.card_univ, Fintype.card_coe] at htotal
  have hS := (norm_nonneg _).trans ha.2.2.1
  have hA : 0 ≤ A := by unfold A; positivity
  have hj := htotal.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h8 : (X.card:ℝ) ≤ 8) hA)
  refine ⟨hj.smooth, (QEstimate.jet_le (zero_le_one.trans hh) hj).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold A BMS.Order.Linear.price
  exact le_of_eq (by ring)

end ConformalQFT.Lattice.Mesh
