import ConformalPhi4.Volume.Reality
import ConformalPhi4.Volume.EndGas

/-! Elementary estimates for exponentiation in the two-jet norm. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Jet

variable {u v : ℝ → ℂ} {δ : ℝ} {n : ℕ}

lemma J_id : D2at (fun x : ℝ => (x:ℂ)) 0 ∧ Jet.J (fun x : ℝ => (x:ℂ)) 0 = 1 := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have he : deriv (fun x : ℝ => (x:ℂ)) = fun _ => 1 := funext fun t => (h t).deriv
  exact ⟨⟨Eventually.of_forall fun t => (h t).differentiableAt,by rw [he]; exact differentiableAt_const _⟩,
    by simp [Jet.J,he]⟩

lemma J_power (n : ℕ) : D2at (fun x : ℝ => (x:ℂ)^n) 0 ∧ Jet.J (fun x : ℝ => (x:ℂ)^n) 0 ≤ 1 := by
  induction n with
  | zero => simp only [pow_zero,J_const,norm_one]; exact ⟨d2at_const _ _,le_rfl⟩
  | succ n ih =>
    simp only [pow_succ]
    exact ⟨ih.1.mul J_id.1,(J_mul_le ih.1 J_id.1).trans (by rw [J_id.2,mul_one]; exact ih.2)⟩

lemma J_exp_aux (hu : D2at u 0) (z : ℂ) :
    Jet.J (fun t => Complex.exp (u t) - z) 0 ≤
      ‖Complex.exp (u 0)-z‖ + Real.exp (Jet.J u 0) * (2*Jet.J u 0 + (Jet.J u 0)^2) := by
  have h₁ : deriv (fun t => Complex.exp (u t) - z) = deriv (fun t => Complex.exp (u t)) := by
    funext t; exact deriv_sub_const _
  have h₂ := (Complex.norm_exp_le_exp_norm (u 0)).trans (Real.exp_le_exp.mpr (norm_le_J _ _))
  have h₃ := (norm_add_le (deriv u 0 ^ 2) (deriv (deriv u) 0)).trans (add_le_add
    ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_J _ _) _))
    (norm_deriv2_le_J _ _))
  have h₄ := mul_le_mul h₂ (norm_deriv_le_J u 0) (norm_nonneg _) (Real.exp_pos _).le
  have h₅ := mul_le_mul h₂ h₃ (norm_nonneg _) (Real.exp_pos _).le
  rw [Jet.J,h₁,deriv_cexp hu,deriv2_cexp hu,norm_mul,norm_mul]
  linarith only [h₄,h₅,mul_nonneg (Real.exp_pos (Jet.J u 0)).le (sq_nonneg (Jet.J u 0))]

lemma J_exp (hu : D2at u 0) :
    Jet.J (fun t => Complex.exp (u t)) 0 ≤ Real.exp (3 * Jet.J u 0) := by
  let b := Jet.J u 0
  have hb := J_nonneg u 0
  have hh := J_exp_aux hu 0
  simp only [sub_zero] at hh
  refine hh.trans ?_
  have he := (Complex.norm_exp_le_exp_norm (u 0)).trans (Real.exp_le_exp.mpr (norm_le_J _ _))
  have hs : (b+1)^2 ≤ Real.exp b ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hb zero_le_one) (Real.add_one_le_exp _) _
  rw [show 3 * Jet.J u 0 = b+b+b by unfold b; ring,Real.exp_add,Real.exp_add]
  exact (add_le_add he le_rfl).trans (by
    change Real.exp b + Real.exp b * (2*b+b^2) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos b).le])

lemma J_exp_diff (hu : D2at u 0) :
    Jet.J (fun t => Complex.exp (u t) - 1) 0 ≤
      4 * Jet.J u 0 * Real.exp (2 * Jet.J u 0) := by
  let b := Jet.J u 0
  have hb : 0 ≤ b := J_nonneg _ _
  have he : ‖Complex.exp (u 0) - 1‖ ≤ Real.exp b * b := by
    have hh := cexp_sub_le (a := u 0) (b := 0) (r := b)
      ((Complex.re_le_norm _).trans (norm_le_J _ _)) hb
    rw [Complex.exp_zero,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_J _ _) (Real.exp_pos _).le)
  refine (J_exp_aux hu 1).trans ((add_le_add he le_rfl).trans ?_)
  change _ + Real.exp b * (2*b+b^2) ≤ 4*b*Real.exp (2*b)
  rw [two_mul,Real.exp_add]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp b)
    (show 0 ≤ b * Real.exp b by positivity)
  have he' := mul_nonneg (sq_nonneg b) (Real.exp_pos b).le
  nlinarith only [h,he',mul_nonneg hb (Real.exp_pos b).le]

lemma J_exp_compare (hu : D2at u 0) (hv : D2at v 0)
    (hv' : Jet.J v 0 ≤ n * (Real.log 2/10))
    (hd : Jet.J (fun t => u t-v t) 0 ≤ n*δ)
    (hx : 0 ≤ δ) (hs : δ ≤ Real.log 2/10) :
    Jet.J (fun t => Complex.exp (u t) - Complex.exp (v t)) 0 ≤
      2^n * (8/Real.log 2) * δ := by
  let w := fun t => u t - v t
  have hw := hu.sub hv
  have he : (fun t => Complex.exp (u t) - Complex.exp (v t)) =
      fun t => Complex.exp (v t) * (Complex.exp (w t)-1) := by
    funext t; rw [mul_sub,← Complex.exp_add,mul_one]; simp [w]
  rw [he]
  refine (J_mul_le hv.cexp (hw.cexp.sub (d2at_const 1 _))).trans
    ((mul_le_mul (J_exp hv) (J_exp_diff hw) (J_nonneg ..) (Real.exp_pos _).le).trans ?_)
  have ht := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  let t := n*(Real.log 2/2)
  have hb : 3*Jet.J v 0 + 2*Jet.J w 0 ≤ t := by
    change Jet.J w 0 ≤ _ at hd
    unfold t; linarith [mul_le_mul_of_nonneg_left hs hn]
  have hy : n ≤ Real.exp t * (2/Real.log 2) := by
    rw [← mul_div_assoc,le_div_iff₀ ht]
    have := Real.add_one_le_exp t
    unfold t at *; linarith
  have hz : Real.exp t * Real.exp t = 2^n := by
    rw [← Real.exp_add,show t+t = n*Real.log 2 by unfold t; ring,
      Real.exp_nat_mul,Real.exp_log zero_lt_two]
  have h₁ := hd.trans (mul_le_mul_of_nonneg_right hy hx)
  calc
    _ = 4 * Jet.J w 0 * Real.exp (3*Jet.J v 0 + 2*Jet.J w 0) := by rw [Real.exp_add]; unfold w; ring
    _ ≤ 4 * (Real.exp t * (2/Real.log 2) * δ) * Real.exp t :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (Real.exp_le_exp.mpr hb)
        (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [← hz]; ring

end
end ConformalPhi4.Volume
