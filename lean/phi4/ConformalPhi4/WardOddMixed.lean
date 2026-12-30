import ConformalPhi4.WardLinearJet

/-! A single odd polynomial on both scales. Only its estimates depend on
the derivative radius. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial

def oddPoly (T : Field σ hσ X →L[ℝ] Field σ hσ X) (f V : Field σ hσ X → ℂ) :
    Field σ hσ X →L[ℝ] ℂ := Complex.exp (V 0) • ((fderiv ℝ f 0).comp T)

def oddRest (T : Field σ hσ X →L[ℝ] Field σ hσ X) (f V : Field σ hσ X → ℂ)
    (v : Field σ hσ X) := f v - oddPoly T f V v * Complex.exp (-V v)

variable {T : Field σ hσ X →L[ℝ] Field σ hσ X} {f V : Field σ hσ X → ℂ}

lemma odd_fderiv (hf : ContDiff ℝ 9 f) (hV : ContDiff ℝ 9 V) (v : Field σ hσ X) :
    fderiv ℝ (oddRest T f V) 0 v = fderiv ℝ f 0 (v - T v) := by
  have h₁ := (hf.differentiable (by norm_num) 0).hasFDerivAt
  have h₂ := ((hV.neg.cexp).differentiable (by norm_num) 0).hasFDerivAt
  have he := (h₁.sub ((oddPoly T f V).hasFDerivAt.mul h₂)).fderiv
  unfold oddRest
  erw [he,map_sub]
  change fderiv ℝ f 0 v - (oddPoly T f V 0 * fderiv ℝ (fun x => Complex.exp (-V x)) 0 v +
    Complex.exp (-V 0) * (Complex.exp (V 0) * fderiv ℝ f 0 (T v))) = _
  rw [map_zero,zero_mul,zero_add]
  rw [← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

lemma odd_parity (hf : ∀ v, f (-v) = -f v) (hV : ∀ v, V (-v) = V v)
    (v : Field σ hσ X) : oddRest T f V (-v) = -oddRest T f V v := by
  rw [oddRest,oddRest,hf,hV,map_neg]; ring

def slopePrice : ℝ≥0∞ := 2^8 * 46

theorem odd_cost {b : ℝ≥0∞}
    (hb : zeroFieldNorm h f ≤ b)
    (ht : ∀ v, directionNorm σ hσ X (T v) ≤ 46 * directionNorm σ hσ X v)
    (hv : ‖Complex.exp (V 0)‖ ≤ 2^8) : LinearBudget h (oddPoly T f V) (slopePrice*b) := by
  intro v u hu hp
  have h₁ := deriv_cost hb (T v) (46*u) (by positivity)
    ((ht v).trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
  have h₂ : ENNReal.ofReal ‖Complex.exp (V 0)‖ ≤ 2^8 :=
    (ENNReal.ofReal_le_ofReal hv).trans_eq (by norm_num)
  change ENNReal.ofReal h * ENNReal.ofReal ‖Complex.exp (V 0) * fderiv ℝ f 0 (T v)‖ ≤ _
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),mul_left_comm]
  refine (mul_le_mul h₂ h₁ zero_le zero_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 46),slopePrice]
  rw [show ENNReal.ofReal 46 = 46 by norm_num]
  ac_rfl

variable (x : X) {z : E3} (hz : z ∈ cube x.val.pos) (B : TraceBound σ hσ X) (full : Bool)
  (ho : Odd L) (hl : 180 ≤ L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
  (hu : ∀ l ∈ X, up (L := L) l ∈ Z) (hd : 7/10 ≤ d) (hd' : d ≤ 3/4)
  (hm : Centered full L x.val)

include ho hl hx h8 hd hd' hm in
theorem odd_origin (hf : ContDiff ℝ 9 f) (hV : ContDiff ℝ 9 V)
    (hfo : ∀ v, f (-v) = -f v) (hve : ∀ v, V (-v) = V v) (r : ℝ) :
    let J := oddRest (approx x hz B full) f V
    zeroFieldNorm r (fun φ => J (shrinkField ho d hu φ)) ≤
      ENNReal.ofReal (gain full L d) * zeroFieldNorm r J := by
  intro J
  let S : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu d⟩
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp : 0 < (L:ℝ) := zero_lt_one.trans_le h1
  have hJ : ContDiff ℝ 9 J := hf.sub ((oddPoly _ _ _).contDiff.mul hV.neg.cexp)
  have hs := Real.rpow_pos_of_pos hp (-d)
  have hs' := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith : -d ≤ 0)
  refine jet_contract (T := S) hJ
    (odd_gain hJ (odd_parity hfo hve) hs hs' (fun v hv => ?_) (cube_gain full ho hd)
      (fun v hv => ?_)) r
  · exact (direction_shrinkField ho hu d v).trans (mul_le_of_le_one_right hs.le hv)
  · refine ⟨S v - approx x hz B full (S v),approx_error x hz B full ho hx h8 hl hd' hm hu v hv,?_⟩
    have idem (v) : approx x hz B full (approx x hz B full v) = approx x hz B full v := by
      have hright := approx_apply v x hz B full
      rw [hright]
      cases full <;> simp [affine,point,linear,map_add,map_sum,map_smul,approx_one,approx_axis]
    unfold J
    rw [odd_fderiv hf hV,odd_fderiv hf hV,map_sub (approx x hz B full),idem,sub_self,sub_zero]

end
end ConformalPhi4.BMS.Projection
