import ConformalQFT.WightmanWickForm

/-! Branches of the conformal multiplier on the right half-plane.
Real matrices commute with conjugation on the complex chart. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ComplexConjugate Real
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1100000
variable {n m : ℕ} {A B : Motion} {z : Points n} {w : Points m} {a b : ℂ}

lemma factor_ne (Δ : ℝ) (ha : 0 < a.re) : factor Δ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (pos_ne ha))

lemma factor_mul (Δ : ℝ) (ha : 0 < a.re) (hb : 0 < b.re) :
    factor Δ (a*b) = factor Δ a * factor Δ b := by
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have h := (Complex.log_mul_eq_add_log_iff (pos_ne ha) (pos_ne hb)).mpr
    ⟨by linarith,by linarith⟩
  simp only [factor,Complex.cpow_def,if_neg (pos_ne ha),if_neg (pos_ne hb),
    if_neg (mul_ne_zero (pos_ne ha) (pos_ne hb)),h,add_mul,Complex.exp_add]

lemma factor_conj (Δ : ℝ) (ha : 0 < a.re) : factor Δ (conj a) = conj (factor Δ a) := by
  rw [factor,factor,Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi (Or.inl ha)),
    Complex.conj_ofReal]

def valid (L : End) (z : Points n) := ∀ i, 0 < (denom L (z i)).re

lemma multiplier_ne {L : End} (Δ : ℝ) (h : valid L z) : multiplier Δ L z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne Δ (h i)

lemma mapped_mul (A : Motion) (h : valid (extend B) z) :
    mapped (extend (A*B)) z = mapped (extend A) (mapped (extend B) z) :=
  funext fun i => act_mul A (pos_ne (h i))

lemma multiplier_mul (Δ : ℝ) (hb : valid (extend B) z) (ha : valid (extend A) (mapped (extend B) z)) :
    multiplier Δ (extend (A*B)) z =
      multiplier Δ (extend A) (mapped (extend B) z) * multiplier Δ (extend B) z := by
  rw [multiplier,multiplier,multiplier,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [denom_mul A (pos_ne (hb i))]
    exact factor_mul Δ (ha i) (hb i)

lemma embed_mirror (a : TubePoint) : embed (mirror a) = bar (embed a) := by
  funext i
  fin_cases i <;> simp [embed,sqr,mirror,bar,
    show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]

lemma denom_mirror (A : Motion) (a : TubePoint) :
    denom (extend A) (mirror a) = conj (denom (extend A) a) := by
  rw [denom,embed_mirror,extend_bar]; rfl

lemma act_mirror (A : Motion) (a : TubePoint) :
    act (extend A) (mirror a) = mirror (act (extend A) a) := by
  funext i
  rw [act,denom_mirror,embed_mirror,extend_bar,mirror,act,map_div₀]
  rfl

lemma mapped_joined (A : Motion) (z : Points n) (w : Points m) :
    mapped (extend A) (joined z w) = joined (mapped (extend A) z) (mapped (extend A) w) := by
  funext i
  cases i using Fin.addCases <;>
    simp only [mapped,Function.comp_apply,joined,Fin.append_left,Fin.append_right,act_mirror]

lemma multiplier_joined (Δ : ℝ) (hz : valid (extend A) z) (w : Points m) :
    multiplier Δ (extend A) (joined z w) =
      conj (multiplier Δ (extend A) z) * multiplier Δ (extend A) w := by
  simp only [multiplier,Fin.prod_univ_add,joined,Fin.append_left,Fin.append_right,denom_mirror,
    map_prod]
  refine congrArg (· * multiplier Δ (extend A) w) ?_
  exact (Finset.prod_congr rfl (fun i _ => factor_conj Δ (hz i.rev))).trans
    (Equiv.prod_comp Fin.revPerm (fun i => conj (factor Δ (denom (extend A) (z i)))))

lemma valid_joined (hz : valid (extend A) z) (hw : valid (extend A) w) :
    valid (extend A) (joined z w) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [joined,Fin.append_left,denom_mirror,Complex.conj_re]; exact hz _
  | right i => rw [joined,Fin.append_right]; exact hw _

@[simp] lemma denom_id (a : TubePoint) : denom (extend 1) a = 1 := by
  rw [denom,extend_one]; rfl

@[simp] lemma act_id (a : TubePoint) : act (extend 1) a = a := by
  funext i
  rw [act,extend_one,denom_id,div_one]
  fin_cases i <;> rfl

@[simp] lemma mapped_id (z : Points n) : mapped (extend 1) z = z := funext fun _ => act_id _
@[simp] lemma multiplier_id (Δ : ℝ) (z : Points n) : multiplier Δ (extend 1) z = 1 := by
  simp [multiplier,factor]

end
end ConformalQFT.Spacetime.Projective
