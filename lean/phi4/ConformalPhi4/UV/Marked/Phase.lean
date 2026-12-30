import ConformalPhi4.UV.Marked.Boxes

/-! 用实 Laplace 检验直接比较特征函数。复数多项式
(1 + i (exp(x/n)-1))^n 只用到 [0,1] 内有限多个实参数，
误差由正负二倍检验的指数矩支付。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Complex (I)
set_option maxHeartbeats 1600000

def factor (y : ℝ) : ℂ := 1 + I * ((Real.exp y:ℂ) - 1)
def phase (y : ℝ) : ℂ := Complex.exp (I * (y:ℂ))

lemma phase_norm (y : ℝ) : ‖phase y‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma factor_norm (y : ℝ) : ‖factor y‖ ≤ Real.exp |y| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h)),abs_of_nonneg h]; linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h)),abs_of_nonpos h]
  linarith [Real.add_one_le_exp y,Real.add_one_le_exp (-y)]

lemma factor_error (y : ℝ) :
    ‖factor y - phase y‖ ≤ (2*y^2) * Real.exp |y| := by
  have hp := Real.one_le_exp (abs_nonneg y)
  by_cases h : |y| ≤ 1
  · have he : factor y - phase y =
        I * ((Real.exp y - 1 - y : ℝ):ℂ) - (phase y - 1 - I*y) := by
      unfold factor; push_cast; ring
    have hz : ‖I*y‖ = |y| := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    have hh := Complex.norm_exp_sub_one_sub_id_le (hz.trans_le h)
    rw [hz,sq_abs] at hh
    have hr := Real.norm_exp_sub_one_sub_id_le (x := y) (by rwa [Real.norm_eq_abs])
    rw [Real.norm_eq_abs y,sq_abs] at hr
    exact (add_le_add hr hh).trans (by nlinarith [sq_nonneg y])
  have hh : 1 ≤ y^2 := by nlinarith [sq_abs y]
  exact (norm_sub_le _ _).trans ((add_le_add (factor_norm _) (phase_norm y).le).trans
    (by nlinarith))

lemma power_error (y : ℝ) (n : ℕ) :
    ‖(factor y)^n - (phase y)^n‖ ≤ n * (2*y^2) * (Real.exp |y|)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show (factor y)^n * factor y - (phase y)^n * phase y =
       ((factor y)^n-(phase y)^n)*factor y + (phase y)^n*(factor y-phase y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,phase_norm,one_pow,one_mul]
    have hh := mul_le_mul ih (factor_norm y) (norm_nonneg _) (by positivity)
    have hu := le_mul_of_one_le_left (norm_nonneg (factor y-phase y))
      (one_le_pow₀ (Real.one_le_exp (abs_nonneg y)) (n := n))
    refine (add_le_add hh (hu.trans (mul_le_mul_of_nonneg_left (factor_error _) (by positivity)))).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]; ring

lemma exp_pay (x : ℝ) :
    x^2 * Real.exp |x| ≤ 2*(Real.exp (2*x)+Real.exp (-2*x)) := by
  have hh := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
  norm_num [Nat.factorial,sq_abs] at hh
  refine (mul_le_mul_of_nonneg_right (show x^2 ≤ 2 * Real.exp |x| by linarith)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,← two_mul]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h,show -x + -x = -2*x by ring]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem phase_error (x : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(factor (x/n))^n - phase x‖ ≤ 4/n * (Real.exp (2*x)+Real.exp (-2*x)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (phase (x/n))^n = phase x := by
    rw [phase,phase,← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    congr 1
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hv : (Real.exp |x/n|)^n = Real.exp |x| := by
    rw [← Real.exp_nat_mul,abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  rw [← he]
  refine (power_error _ _).trans ?_
  rw [hv,show (n:ℝ)*(2*(x/n)^2)*Real.exp |x| = 2/n*(x^2 * Real.exp |x|) by field_simp]
  exact (mul_le_mul_of_nonneg_left (exp_pay x) (by positivity : 0 ≤ 2/(n:ℝ))).trans_eq (by ring)

end
end ConformalPhi4.Flow.FC.UV.Marked
