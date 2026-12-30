import ConformalPhi4.WardProbeShell

/-! Bounds for the actual covariance smear, uniform at every bare
depth and independent of epsilon on the preliminary interval. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}

def amplitudeBound (D : DCutoff) (P : Plan N) (M : ℝ) :=
  D.massD [] * ((P.L:ℝ)⁻¹)^(-2:ℝ) * M

lemma amplitude_nonneg (D : DCutoff) (P : Plan N) (hM : 0 ≤ M) :
    0 ≤ amplitudeBound D P M :=
  mul_nonneg (mul_nonneg (D.massD_nonneg _) (by positivity)) hM

variable (A)

lemma full_slice (P : Plan N) (n : ℕ) : (P.L:ℝ)⁻¹ ≤ (P.L:ℝ)^n :=
  (inv_le_one_of_one_le₀ P.L1.le).trans (one_le_pow₀ P.L1.le)

lemma probe_eq (f : Test) (n : ℕ) (x : R3) :
    probeMean A f n x =
      (smear D (dim_lower A) (inv_pos.mpr (zero_lt_one.trans P.L1))
        (full_slice P n) f : E3 → ℝ) x.ofLp :=
  (smear_eq D _ _ _ _ _).symm

lemma probe_cont (f : Test) (n : ℕ) : Continuous (probeMean A f n) := by
  rw [funext (probe_eq A f n)]
  exact (sm_cont _).comp euclid.symm.continuous

lemma probe_small (hf : BoundedTest R M f) (n : ℕ) (x : R3) :
    |probeMean A f n x| ≤ amplitudeBound D P M := by
  have h₀ : ∀ x, |(pw [] (raw f) : E3 → ℝ) x| ≤ M := by
    intro y
    have h := hf.2.2 0 (mem_mi.mpr (by simp)) y
    rwa [pa_zero] at h
  rw [probe_eq]
  have hp := inv_pos.mpr (zero_lt_one.trans P.L1)
  refine (smear_bound D (dim_lower A) hp (full_slice P n) (dim_upper A) [] hf.2.1 h₀ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp (inv_le_one_of_one_le₀ P.L1.le)
      (by linarith [dim_lower A])) (D.massD_nonneg _)) hf.2.1

lemma missing_bound : |missing A| ≤ D.supD [] := by
  have h := D.shell_bound (dim_lower A) (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one [] 0
  rw [pw_nil,D.shell_value _ _ zero_le_one,map_zero] at h
  have hp := Real.rpow_le_one_of_one_le_of_nonpos P.L1.le
    (show -(2*scalingDimension ε) ≤ 0 by linarith [dim_lower A])
  rw [missing,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (P.L:ℝ)^(-(2*scalingDimension ε)))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans h

lemma probe_support (hf : tsupport f ⊆ Metric.closedBall 0 R) (n : ℕ)
    {x : R3} (hx : R + P.L ≤ ‖x‖) : probeMean A f n x = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : f y = 0
  · exact mul_eq_zero_of_right _ hy
  have h := Metric.mem_closedBall.mp (hf (subset_tsupport f hy))
  rw [dist_zero_right] at h
  have h₁ := norm_add_le (x-y) y
  rw [sub_add_cancel] at h₁
  have hp := zero_lt_one.trans P.L1
  refine mul_eq_zero_of_left (slice_zero D (inv_pos.mpr hp) (full_slice P n) _ ?_) _
  rw [← div_eq_inv_mul,le_div_iff₀ hp]; linarith

lemma probe_cpt (hf : tsupport f ⊆ Metric.closedBall 0 R) (n : ℕ) :
    HasCompactSupport (probeMean A f n) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (R+P.L)) fun x hx =>
    probe_support A hf n (le_of_not_ge (by simpa [Metric.mem_closedBall] using hx))

lemma probe_smul (a : ℝ) (f : Test) (n : ℕ) (x : R3) :
    probeMean A (a • f) n x = a * probeMean A f n x := by
  simp only [probeMean,SchwartzMap.smul_apply,smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)

lemma probe_minor (hf : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) (n : ℕ) (x : R3) :
    (∫ y, core D (x-y) * f y) ≤ probeMean A f n x := by
  have h₁ := Cov141.PU_cont (by norm_num : (1:ℝ) ≤ 2*(3/4)) D.u_cont (1/2) 1
  have h₂ := Cov141.PU_cont (dim_lower A) D.u_cont (P.L:ℝ)⁻¹ ((P.L:ℝ)^n)
  refine integral_mono (((h₁.comp (continuous_const.sub continuous_id)).mul f.continuous).integrable_of_hasCompactSupport
    hf.mul_left) (((h₂.comp (continuous_const.sub continuous_id)).mul f.continuous).integrable_of_hasCompactSupport
    hf.mul_left) (fun y => ?_)
  exact mul_le_mul_of_nonneg_right (core_le A _ _) (hn y)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
