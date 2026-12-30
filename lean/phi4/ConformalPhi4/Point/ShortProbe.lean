import ConformalPhi4.Point.EndProbe

/-! 只用 [1,2] 的正壳层作为移动探针。n ≥ 1 时这一段已经在
平移场 H_n 内，故读数的比较可在 m=0 完成。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open BMS Tiling Classical Volume EndPoint FSp
set_option maxHeartbeats 1600000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {n : ℕ} {f : Test}

def shortMean (D : DCutoff) := ∫ y, D.P (1/2) 1 2 (0-y) * shellTest D y

lemma short_pos (hd : ∃ x, D.g x ≠ 0) : 0 < shortMean D := by
  have h₁ : 0 < D.P (1/2) 1 2 0 := by
    apply intervalIntegral.integral_pos (by norm_num)
      (Cov141.cont_int (by norm_num : (1:ℝ) ≤ 2*(1/2)) D.u_cont (0:R3)).continuousOn
    · intro t ht
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1.le) _) (shell_nn D _)
    exact ⟨1,by norm_num,by simpa using shell_strict hd⟩
  have h₂ (x) : 0 ≤ D.P (1/2) 1 2 x := by
    rw [DCutoff.P,Cov141.PU,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1.le) _) (shell_nn D _)
  have hc := (Cov141.PU_cont (by norm_num : (1:ℝ) ≤ 2*(1/2)) D.u_cont 1 2).comp
    (continuous_const (y := (0:R3)) |>.sub continuous_id)
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hc.mul (shellTest D).continuous) (shell_supported D).mul_left
    (fun y => mul_nonneg (h₂ _) (shell_nn D y)) (x := 0) ?_
  rw [sub_self]
  exact mul_ne_zero h₁.ne' (shell_strict hd).ne'

lemma short_lower (A : D.Dynamics P ε) (hn : 1 ≤ n) :
    shortMean D ≤ (offset A n (shellTest D):E3 → ℝ) 0 := by
  have hL : (2:ℝ) ≤ P.L := by exact_mod_cast (show 2 ≤ P.L by have := P.L180; omega)
  have hp : (2:ℝ) ≤ (P.L:ℝ)^n := hL.trans (by simpa using pow_le_pow_right₀ P.L1.le hn)
  have hd := dim_lower A
  have h₀ : (1:ℝ) ≤ 2*(1/2) := by norm_num
  have hc (d b : ℝ) (hd : 1 ≤ 2*d) := (Cov141.PU_cont hd D.u_cont 1 b).comp
    (continuous_const (y := (0:R3)) |>.sub continuous_id)
  have hi (d b : ℝ) (hd : 1 ≤ 2*d) :=
    ((hc d b hd).mul (shellTest D).continuous).integrable_of_hasCompactSupport (μ := volume)
      (shell_supported D).mul_left
  rw [offset,H_shift,map_zero]
  refine integral_mono (hi _ _ h₀) (hi _ _ hd) fun x => mul_le_mul_of_nonneg_right ?_ (shell_nn D x)
  have h := Cov141.cont_int hd D.u_cont (0-x)
  refine le_trans (b := D.P (scalingDimension ε) 1 2 (0-x)) ?_
    (intervalIntegral.integral_mono_interval le_rfl (by norm_num) hp ?_
      (h.intervalIntegrable _ _))
  · refine intervalIntegral.integral_mono_on (by norm_num)
      ((Cov141.cont_int h₀ D.u_cont (0-x)).intervalIntegrable _ _)
      (h.intervalIntegrable _ _) fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht.1 (by linarith)) (shell_nn D _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1.le) _) (shell_nn D _)

lemma offset_center (A : D.Dynamics P ε) (n : ℕ) (hf : HasCompactSupport f) (z : E3) :
    (offset A n (recenter f hf (-euclid z)):E3 → ℝ) z = (offset A n f:E3 → ℝ) 0 := by
  rw [offset,H_shift,offset,H_shift,map_zero]
  conv_lhs => rw [← integral_add_right_eq_self _ (euclid z)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [recenter_apply,add_neg_cancel_right,show euclid z - (y + euclid z) = 0-y by abel])

lemma offset_size (A : D.Dynamics P ε) (n : ℕ) (hf : BoundedTest R M f) (z : E3) :
    |(offset A n f:E3 → ℝ) z| ≤ D.massD [] * M := by
  have h := hf.2.2 0 (mem_mi.mpr (by simp))
  simp_rw [pa_zero] at h
  simpa only [pw_nil] using H_bound D (dim_lower A) P.L1.le (dim_upper A) n [] hf.2.1
    (f := f) (by simpa only [pw_nil] using h) z

lemma shell_ball (D : DCutoff) : ∃ M, BoundedTest 1 M (shellTest D) := by
  obtain ⟨_,M,h⟩ := boundedTest_of_compact (f := shellTest D) (shell_supported D)
  refine ⟨M,closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,h.2⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hn => hx (D.u_support _ hn.le)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
