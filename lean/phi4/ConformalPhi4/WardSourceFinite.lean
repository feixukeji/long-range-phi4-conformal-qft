import ConformalPhi4.WardSourceWeight

/-! 对有限个点的外源，给出联合高斯性所需的方差界和精确协方差式。 -/

open Finset MeasureTheory ProbabilityTheory
namespace ConformalPhi4.BMS.FluctuationLaw

open Flow Flow.FC
noncomputable section

variable {K₁ ε : ℝ} {σ L : ℕ} {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D)

def sample (S : Finset E3) (j : E3 → ℝ) (ζ : Sm) := ∑ x ∈ S, j x * (ζ : E3 → ℝ) x

include M in
theorem kernel_bound (x y : E3) : |(D.Γ : E3 → ℝ) (x-y)| ≤ (D.Γ : E3 → ℝ) 0 := by
  have h (z : E3) : ∫ ζ, ((ζ : E3 → ℝ) z)^2 ∂M.P = (D.Γ : E3 → ℝ) 0 := by
    simpa only [pow_two,sub_self] using M.covariance z z
  have hg (z) := (M.gaussian.hasGaussianLaw_eval z).memLp_two
  rw [← M.covariance]
  calc _ ≤ ∫ ζ, |(ζ : E3 → ℝ) x * (ζ : E3 → ℝ) y| ∂M.P := abs_integral_le_integral_abs
       _ ≤ ∫ ζ, (((ζ : E3 → ℝ) x)^2 + ((ζ : E3 → ℝ) y)^2)/2 ∂M.P := by
          refine integral_mono ((hg x).integrable_mul (hg y)).abs
            (((hg x).integrable_sq.add (hg y).integrable_sq).div_const _) fun ζ => ?_
          dsimp only
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg ((ζ : E3 → ℝ) x + (ζ : E3 → ℝ) y),
            sq_nonneg ((ζ : E3 → ℝ) x - (ζ : E3 → ℝ) y)]
       _ = _ := by
          erw [integral_div,integral_add (hg x).integrable_sq (hg y).integrable_sq,h,h]; ring

theorem sample_gaussian (S : Finset E3) (j : E3 → ℝ) :
    HasGaussianLaw (sample S j) M.P := (M.gaussian.smul j).hasGaussianLaw_fun_sum

theorem sample_centered (S : Finset E3) (j : E3 → ℝ) :
    ∫ ζ, sample S j ζ ∂M.P = 0 := by
  unfold sample
  rw [integral_finsetSum _ (fun x _ => (M.gaussian.hasGaussianLaw_eval x).integrable.const_mul (j x))]
  exact sum_eq_zero fun x _ => by rw [integral_const_mul,M.centered,mul_zero]

theorem sample_variance (S : Finset E3) (j : E3 → ℝ) :
    Var[sample S j;M.P] = ∑ x ∈ S, ∑ y ∈ S, j x * j y * (D.Γ : E3 → ℝ) (x-y) := by
  have hi (x y) : Integrable (fun ζ : Sm => j x * (ζ : E3 → ℝ) x * (j y * (ζ : E3 → ℝ) y)) M.P :=
    ((M.gaussian.hasGaussianLaw_eval x).memLp_two.const_mul (j x)).integrable_mul
      ((M.gaussian.hasGaussianLaw_eval y).memLp_two.const_mul (j y))
  have := M.probability
  rw [variance_eq_integral (M.sample_gaussian S j).aemeasurable,M.sample_centered]
  simp only [sub_zero,sample,pow_two,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  refine sum_congr rfl fun y _ => ?_
  rw [← M.covariance,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ζ => mul_mul_mul_comm _ _ _ _)

theorem sample_variance_le (S : Finset E3) (j : E3 → ℝ) :
    Var[sample S j;M.P] ≤ (D.Γ : E3 → ℝ) 0 * (∑ x ∈ S, |j x|)^2 := by
  rw [M.sample_variance,pow_two,sum_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm _ (|j x| * |j y|)]
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (M.kernel_bound x y) (by positivity))

end
end ConformalPhi4.BMS.FluctuationLaw
