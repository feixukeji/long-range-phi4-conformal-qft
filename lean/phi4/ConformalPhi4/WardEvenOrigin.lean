import ConformalPhi4.WardEvenGain
import ConformalPhi4.WardAffineProject

/-! The local central even contraction. The hypotheses at the origin
are exactly the scalar, quadratic, mixed and quartic matching conditions. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial

def flat (z : E3) (f : Field σ hσ X → ℂ) : Prop :=
  let o := Spatial.one σ hσ X
  f 0 = 0 ∧ hess f o o = 0 ∧ (∀ i, hess f o (axis σ hσ X z i) = 0) ∧
    iteratedFDeriv ℝ 4 f 0 (fun _ => o) = 0

variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) {f : Field σ hσ X → ℂ}

theorem flat.pairs (hf : flat z f) (hs : ContDiff ℝ 9 f) (v w : Field σ hσ X) :
    hess f (point x hz v) (point x hz w) = 0 ∧
    hess f (point x hz v) (affine x hz w) = 0 ∧ hess f (affine x hz v) (point x hz w) = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ f 0 := hs.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have h₁ (v w : Field σ hσ X) : hess f (point x hz v) (point x hz w) = 0 := by
    simp [point,map_smul,smul_apply,hf.2.1]
  have h₂ (v w : Field σ hσ X) : hess f (point x hz v) (affine x hz w) = 0 := by
    rw [affine,map_add,h₁,zero_add]
    simp [point,linear,map_smul,smul_apply,map_sum,hf.2.2.1]
  exact ⟨h₁ v w,h₂ v w,(hsymm _ _).trans (h₂ w v)⟩

theorem flat.four (hf : flat z f) (v : Fin 4 → Field σ hσ X) :
    iteratedFDeriv ℝ 4 f 0 (fun j => point x hz (v j)) = 0 := by
  unfold point
  rw [ContinuousMultilinearMap.map_smul_univ,hf.2.2.2,smul_zero]

def evenRate (L : ℕ) (d : ℝ) := 12150 * (L:ℝ)^(-(2*d+2))

lemma exponents (hl : 1 ≤ (L:ℝ)) (hd : 7/10 ≤ d) :
    let a := (L:ℝ)^(-d)
    let t := (L:ℝ)⁻¹
    let b := evenRate L d
    a*(90*t)*(a*(90*t)) + a*(a*(2025*t^2)) + a*(2025*t^2)*a ≤ b ∧
      4*(a*(90*t)*a^3) ≤ b ∧ a^6 ≤ b := by
  intro a t b
  have hp := zero_lt_one.trans_le hl
  have he : b = 12150 * (a^2*t^2) := by
    unfold b evenRate a t
    rw [← Real.rpow_neg_one,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 2; push_cast; ring
  have ht : 0 ≤ t := inv_nonneg.mpr hp.le
  have h : a^2 ≤ t := by
    unfold a t
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
  rw [he]
  refine ⟨le_of_eq (by ring),?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ a^2*t from by positivity)
    linarith only [h₁,show 0 ≤ a^2*t^2 by positivity]
  · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h 2) (sq_nonneg a)
    linarith only [h',show 0 ≤ a^2*t^2 by positivity]

include hz in
theorem even_origin (ho : Odd L) (hl : 180 ≤ L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
    (hu : ∀ l ∈ X, up (L := L) l ∈ Z) (hd : 7/10 ≤ d)
    (hm : ∀ j, x.val.pos j = L * (up (L := L) x.val).pos j)
    (hf : ContDiff ℝ 9 f) (he : ∀ v, f (-v) = f v) (hz' : flat z f) (r : ℝ) :
    zeroFieldNorm r (fun φ => f (shrinkField ho d hu φ)) ≤
      ENNReal.ofReal (evenRate L d) * zeroFieldNorm r f := by
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu d⟩
  let a := (L:ℝ)^(-d)
  let t := (L:ℝ)⁻¹
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le h1
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have ht : 0 < t := inv_pos.mpr hp
  have hc (v) (hv : directionNorm σ hσ Z v ≤ 1) : directionNorm σ hσ X (T v) ≤ a :=
    (direction_shrinkField ho hu d v).trans (mul_le_of_le_one_right ha.le hv)
  have hp' (v) (hv : directionNorm σ hσ Z v ≤ 1) :=
    (constant_le (T v) x hz).trans (hc v hv)
  have hl' (v) (hv : directionNorm σ hσ Z v ≤ 1) := point_gain x ho hl hx h8 hu hz d v hv
  have hr (v) (hv : directionNorm σ hσ Z v ≤ 1) := affine_gain x ho hl hx h8 hu hz d v hv hm
  obtain ⟨h₂,h₄,h₆⟩ := exponents h1 hd
  have hδ : 0 < a*(90*t) := by positivity
  have hρ : 0 < a*(2025*t^2) := by positivity
  exact jet_contract hf (even_gain (T := T) hf he hz'.1 ha
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)) hc h₆
    (second_gain ha hδ hρ hp' hl' hr (flat.pairs x hz hz' hf) h₂)
    (fourth_gain ha hδ hc hp' hl' (flat.four x hz hz') h₄)) r

end
end ConformalPhi4.BMS.Projection
