import ConformalPhi4.Limit.Separated

/-! 扩大截断时散度和向量场的统一二次增长界。 -/
open MeasureTheory Filter Topology Finset
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff

def growth2 (x : E3) : ℝ := (1+‖x‖)^2

lemma growth2_nn (x : E3) : 0 ≤ growth2 x := sq_nonneg _

lemma growth2_bound (x : E3) :
    1 ≤ growth2 x ∧ ‖x‖ ≤ growth2 x ∧ ‖x‖^2 ≤ growth2 x := by
  unfold growth2
  have := norm_nonneg x
  exact ⟨one_le_pow₀ (by linarith),by nlinarith,by nlinarith⟩

def smoothWindow {a : ℝ} (ha : 0 < a) : Sm :=
  ⟨(window ha) ∘ euclid, (window ha).contDiff.comp euclid.contDiff⟩

lemma window_scale {a : ℝ} (ha : 0 < a) :
    smoothWindow ha = scl 1 a⁻¹ (smoothWindow zero_lt_one) := by
  ext x
  change window ha (euclid x) = 1 * window zero_lt_one (euclid (a⁻¹ • x))
  rw [one_mul,map_smul,(window ha).apply,(window zero_lt_one).apply,sub_zero,sub_zero,smul_smul]
  have e : (window ha).rOut / (window ha).rIn =
      (window zero_lt_one).rOut / (window zero_lt_one).rIn := by
    change a/5/(a/6) = (1:ℝ)/5/(1/6); field_simp
  have h : (window ha).rIn⁻¹ = (window zero_lt_one).rIn⁻¹ * a⁻¹ := by
    change (a/6)⁻¹ = ((1:ℝ)/6)⁻¹ * a⁻¹; field_simp
  rw [e,h]

lemma window_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 1 ≤ a → ∀ ha : 0 < a, ∀ ν x,
    |(pd ν (smoothWindow ha) : E3 → ℝ) x| ≤ B := by
  have hc : Cs (smoothWindow zero_lt_one) :=
    (window zero_lt_one).hasCompactSupport.comp_homeomorph euclid.toHomeomorph
  choose B hB hb using fun ν => CD.ex_sup (pd_cpt hc ν)
  refine ⟨∑ i, B i,sum_nonneg fun _ _ => hB _,fun a ha hp ν x => ?_⟩
  rw [window_scale hp,pd_scl,scl_apply,one_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ha)).trans
    ((hb ν _).trans (single_le_sum (f := B) (fun _ _ => hB _) (mem_univ _)))

def polyCost (α : ℝ) (b : R3) := |α| + 8 * ‖b‖

lemma polyCost_nn (α : ℝ) (b : R3) : 0 ≤ polyCost α b := by unfold polyCost; positivity

lemma coeff_abs (α : ℝ) (b : R3) (x : E3) :
    |coeff α b (euclid x)| ≤ polyCost α b * growth2 x := by
  have h := (abs_real_inner_le_norm b (euclid x)).trans
    (mul_le_mul_of_nonneg_left (euclid_bound x) (norm_nonneg _))
  obtain ⟨hx,hy,_⟩ := growth2_bound x
  rw [coeff,polyCost,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hx) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h,mul_le_mul_of_nonneg_left hy (norm_nonneg b),
    mul_nonneg (norm_nonneg b) (growth2_nn x)]

lemma gen_bound (α : ℝ) (b : R3) (ν : Fin 3) (x : E3) :
    |gen α b ν x| ≤ polyCost α b * growth2 x := by
  have hu : |x ν| ≤ ‖x‖ := norm_le_pi_norm x ν
  have hv : |b ν| ≤ ‖b‖ := PiLp.norm_apply_le b ν
  have h := (abs_real_inner_le_norm b (euclid x)).trans
    (mul_le_mul_of_nonneg_left (euclid_bound x) (norm_nonneg _))
  have hp : |α+2*⟪b,euclid x⟫| ≤ |α|+2*(‖b‖*(2*‖x‖)) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left h zero_le_two
  rw [gen]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖euclid x‖)]
  refine (add_le_add (mul_le_mul hp hu (abs_nonneg _) (by positivity))
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (euclid_bound x) 2) hv
      (abs_nonneg _) (sq_nonneg _))).trans ?_
  unfold polyCost
  linarith only [mul_le_mul_of_nonneg_left (growth2_bound x).2.1 (abs_nonneg α),
    mul_le_mul_of_nonneg_left (growth2_bound x).2.2 (norm_nonneg b)]

lemma trunc_bound {a : ℝ} (ha : 0 < a) (α : ℝ) (b : R3) (ν : Fin 3) (x : E3) :
    |truncated ha α b ν x| ≤ polyCost α b * growth2 x := by
  rw [truncated,abs_mul,abs_of_nonneg (window ha).nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (window ha).le_one).trans (gen_bound ..)

theorem sigma_bound (α : ℝ) (b : R3) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ a : ℝ, 1 ≤ a → ∀ ha : 0 < a, ∀ x, |sigma ha α b x| ≤ B * growth2 x := by
  obtain ⟨C,hC,h⟩ := window_deriv_bound
  have hp := polyCost_nn α b
  refine ⟨(1+C)*polyCost α b,by positivity,fun a ha ha' x => ?_⟩
  have hv (ν) : |fderiv ℝ (truncated ha' α b ν) x (Pi.single ν 1)| ≤
      (1+C)*polyCost α b * growth2 x := by
    have he : truncated ha' α b ν = fun y => (smoothWindow ha' : E3 → ℝ) y * gen α b ν y := rfl
    rw [he,fderiv_fun_mul (sm_diff _ _) ((gen_smooth ..).differentiable (by simp) _)]
    simp only [add_apply,smul_apply,smul_eq_mul,gen_diagonal]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (smoothWindow ha' : E3 → ℝ) x from
      (window ha').nonneg)]
    have h₁ := (mul_le_of_le_one_left (abs_nonneg (coeff α b (euclid x)))
      ((window ha').le_one (x := euclid x))).trans (coeff_abs α b x)
    have h₂ := mul_le_mul (gen_bound α b ν x) (h a ha ha' ν x) (abs_nonneg _)
      (mul_nonneg hp (growth2_nn _))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  rw [sigma,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun ν _ => hv ν)).trans_eq ?_)
  simp; ring

end
end ConformalPhi4.Limit
