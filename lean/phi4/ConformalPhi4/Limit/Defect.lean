import ConformalPhi4.Limit.Boundary

/-! 上端二点项的对称化，及局部缺陷的物理坐标。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

def defect (D : DCutoff) (r : ResponseFields) (x : E3) :=
  r.N x + 1/2 * ∫ y, D.u (euclid (x-y)) * r.Q (x,y)

def defectPoint (D : DCutoff) (Λ : ℝ) (r : ResponseFields) (x : R3) :=
  Λ^3 * defect D r (barePoint Λ x)

def endLeft (D : DCutoff) (Δ t α : ℝ) (b : R3) (r : ResponseFields) (p : E3 × E3) :=
  coeff α b (euclid p.1) * (t^(2*Δ) * D.u (t • euclid (p.1-p.2))) * r.Q p

variable {s t Δ Λ : ℝ} {D : DCutoff} {r : ResponseFields}

lemma u_bound (D : DCutoff) (x : R3) : |D.u x| ≤ D.supD [] := by
  have h := CD.le_supAbs (pw_cpt D.shell_compact []) (WithLp.ofLp x)
  rw [pw_nil,D.shell_eq] at h; exact h

lemma endLeft_int (D : DCutoff) (Δ : ℝ) (hs : 0 < s) (ht : s ≤ t)
    (hr : RegularFields r) (hi : Tails r s) (α : ℝ) (b : R3) :
    Integrable (endLeft D Δ t α b r) := by
  have hp := hs.trans_le ht
  have hm : Continuous (fun p : E3 × E3 => coeff α b (euclid p.1) *
      (t^(2*Δ) * D.u (t • euclid (p.1-p.2)))) := by
    have := D.u_cont; unfold coeff; fun_prop
  let M := polyCost α b * (t^(2*Δ) * D.supD [])
  refine (hi.pair.abs.const_mul M).mono' (hm.measurable.mul hr.pair.1).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [endLeft,Real.norm_eq_abs,abs_mul,abs_mul (tubeWeight s p),
    abs_of_nonneg (tubeWeight_nn _ _),← mul_assoc M]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [tubeWeight]
  split
  · rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
    refine (mul_le_mul (coeff_abs α b _) (mul_le_mul_of_nonneg_left (u_bound D _) (by positivity))
      (by positivity) (mul_nonneg (polyCost_nn ..) (growth2_nn _))).trans ?_
    rw [mul_right_comm (polyCost ..)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (growth2_nn _))
      (mul_nonneg (polyCost_nn ..) (mul_nonneg (by positivity) (D.supD_nonneg _)))
  rename_i hn
  have h : 1 ≤ ‖t • euclid (p.1-p.2)‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,← inv_mul_le_iff₀ hp,mul_one]
    refine (inv_anti₀ hs ht).trans ?_
    exact (not_le.mp hn).le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid (p.1-p.2)) i)
  rw [D.u_support _ h,mul_zero,mul_zero,abs_zero,mul_zero]

lemma sym_integral {F G : E3 × E3 → ℝ} (h : Integrable F)
    (e : ∀ p, G p = (F p + F p.swap) / 2) :
    Integrable G ∧ (∫ z, G z) = ∫ z, F z := by
  have h' : Integrable (fun p : E3 × E3 => F p.swap) :=
    (show Integrable F (volume.prod volume) from h).swap
  have he : (∫ p, F (Prod.swap p)) = ∫ p, F p :=
    integral_prod_swap (μ := volume) (ν := volume) F
  have heq : G = fun p => (F p + F p.swap)/2 := funext e
  rw [heq]
  refine ⟨(h.add h').div_const 2,?_⟩
  rw [integral_div,integral_add h h',he]
  ring

lemma pair_sym (D : DCutoff) (Δ Λ : ℝ) (hs : 0 < s) (ht : s ≤ t)
    (hr : RegularFields r) (hi : Tails r s) (α : ℝ) (b : R3) :
    Integrable (fun p : E3 × E3 => endKernel D Δ Λ t (coeff α b) p.1 p.2 * r.Q p) ∧
    (∫ p : E3 × E3, endKernel D Δ Λ t (coeff α b) p.1 p.2 * r.Q p) =
      ∫ p, endLeft D Δ t α (Λ⁻¹ • b) r p := by
  let F := endLeft D Δ t α (Λ⁻¹ • b) r
  have e (p : E3 × E3) : endKernel D Δ Λ t (coeff α b) p.1 p.2 * r.Q p =
      (F p + F p.swap) / 2 := by
    rcases p with ⟨x,y⟩
    have hu (z : R3) : D.u (-z) = D.u z := D.u_invariant (LinearIsometryEquiv.neg ℝ) z
    simp only [endKernel,coeff_bare,F,endLeft,Prod.swap_prod_mk,hr.symm y x,
      show y-x = -(x-y) by abel,map_neg,smul_neg,hu]
    ring
  exact sym_integral (endLeft_int D Δ hs ht hr hi α (Λ⁻¹ • b)) e

lemma coeff_pair_int (α : ℝ) (b : R3) {F : E3 → ℝ} (hm : Measurable F)
    (hi : Integrable (fun x => growth2 x * F x)) :
    Integrable (fun x => coeff α b (euclid x) * F x) := by
  have hv : Continuous fun x => coeff α b (euclid x) := by unfold coeff; fun_prop
  refine (hi.abs.const_mul (polyCost α b)).mono' (hv.measurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (growth2_nn x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_abs ..) (abs_nonneg _)

theorem pair_defect (D : DCutoff) (Δ : ℝ) (hs : 0 < s) (ht : s ≤ 1)
    (hr : RegularFields r) (hi : Tails r s) (hl : 0 < Λ) (α : ℝ) (b : R3) :
    (∫ x, coeff α (Λ⁻¹ • b) (euclid x) * r.N x) +
      1/2 * (∫ p, endLeft D Δ 1 α (Λ⁻¹ • b) r p) =
      ∫ x, coeff α b x * defectPoint D Λ r x := by
  have h₁ := coeff_pair_int α (Λ⁻¹ • b) hr.act.1 hi.act
  have h₂ : Integrable (endLeft D Δ 1 α (Λ⁻¹ • b) r) (volume.prod volume) :=
    endLeft_int D Δ hs ht hr hi _ _
  have he : (∫ p, endLeft D Δ 1 α (Λ⁻¹ • b) r p) =
      ∫ x, ∫ y, endLeft D Δ 1 α (Λ⁻¹ • b) r (x,y) := integral_prod _ h₂
  rw [he,← integral_const_mul,← integral_add h₁ (h₂.integral_prod_left.const_mul _)]
  refine Eq.trans ?_ (defect_scale hl (coeff α b) (defect D r))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [endLeft,Real.one_rpow,one_smul,one_mul,defect,coeff_bare,mul_assoc,integral_const_mul]
  ring

end
end ConformalPhi4.Limit
