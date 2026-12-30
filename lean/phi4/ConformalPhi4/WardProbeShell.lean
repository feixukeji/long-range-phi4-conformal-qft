import ConformalPhi4.WardGaussianWick
import ConformalPhi4.TheoremDReference

/-! A nonnegative compact test and a single fixed positive shell
which minorizes every one-step Gaussian mean. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}

lemma shell_nn (D : DCutoff) (x : R3) : 0 ≤ D.u x :=
  integral_nonneg fun _ => mul_nonneg (D.nonneg _) (D.nonneg _)

lemma shell_strict (hD : ∃ x, D.g x ≠ 0) : 0 < D.u 0 := by
  simp only [DCutoff.u,zero_sub,even_g]
  obtain ⟨x,hx⟩ := hD
  have hc := HasCompactSupport.intro (f := D.g) (isCompact_closedBall 0 (1/2))
    fun x hx => D.support x (by simpa [Metric.mem_closedBall] using hx)
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (D.smooth.continuous.mul D.smooth.continuous) hc.mul_right (fun _ => mul_self_nonneg _)
    (mul_ne_zero hx hx)

lemma shell_supported (D : DCutoff) : HasCompactSupport D.u :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx =>
    D.u_support x (le_of_not_ge (by simpa [Metric.mem_closedBall] using hx))

def shellTest (D : DCutoff) : Test :=
  (shell_supported D).toSchwartzMap (by
    have h : D.u = (D.shell : E3 → ℝ) ∘ euclid.symm := funext fun x => (D.shell_eq x.ofLp).symm
    rw [h]
    exact (sm D.shell).comp euclid.symm.contDiff)

def core (D : DCutoff) := D.P (3/4) (1/2) 1

lemma core_nn (D : DCutoff) (x : R3) : 0 ≤ core D x := by
  rw [core,DCutoff.P,Cov141.PU,intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans ht.1.le) _) (shell_nn D _)

lemma core_strict (hD : ∃ x, D.g x ≠ 0) : 0 < core D 0 := by
  apply intervalIntegral.integral_pos (by norm_num)
    (Cov141.cont_int (by norm_num : (1:ℝ) ≤ 2*(3/4)) D.u_cont (0:R3)).continuousOn
  · intro t ht
    exact mul_nonneg (Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans ht.1.le) _) (shell_nn D _)
  exact ⟨1,by norm_num,by simpa using shell_strict hD⟩

variable (A)
include A in
theorem core_le (n : ℕ) (x : R3) :
    core D x ≤ D.P (scalingDimension ε) (P.L:ℝ)⁻¹ ((P.L:ℝ)^n) x := by
  have ha : (P.L:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
      (show 2 ≤ P.L by have := P.L180; omega))
  have hl := zero_lt_one.trans P.L1
  have hd := dim_lower A
  have ht := dim_upper A
  have h := (Cov141.cont_int hd D.u_cont x)
  refine le_trans (b := D.P (scalingDimension ε) (1/2) 1 x) ?_
    (intervalIntegral.integral_mono_interval ha (by norm_num) (one_le_pow₀ P.L1.le)
      ?_ (h.intervalIntegrable _ _))
  · refine intervalIntegral.integral_mono_on (by norm_num)
      ((Cov141.cont_int (by norm_num : (1:ℝ) ≤ 2*(3/4)) D.u_cont x).intervalIntegrable _ _)
      (h.intervalIntegrable _ _) fun t ht' => ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge
      ((by norm_num : (0:ℝ) < 1/2).trans_le ht'.1) ht'.2 (by linarith)) (shell_nn D _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  exact mul_nonneg (Real.rpow_nonneg ((inv_pos.mpr hl).le.trans ht'.1.le) _) (shell_nn D _)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
