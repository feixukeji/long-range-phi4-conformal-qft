import ConformalPhi4.WardProbeAmplitude
import ConformalPhi4.TheoremDInput

/-! §7 nong 的主项。使用同一个固定测试 D.g。对每个 n 和每个 m ≥ 1，
在实际临界耦合上得到严格正的、深度无关的 ε 系数。
不必先证明 g_n 在紫外极限的收敛。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Initial
set_option maxHeartbeats 1200000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {n m : ℕ}

lemma localTest_support (D : DCutoff) : HasCompactSupport D.g :=
  HasCompactSupport.intro (isCompact_closedBall (0:R3) (1/2)) fun x hx =>
    D.support _ (by simpa [Metric.mem_closedBall] using hx)

def localTest (D : DCutoff) : Test := (localTest_support D).toSchwartzMap D.smooth
lemma localTest_cpt (D : DCutoff) : HasCompactSupport (localTest D) := localTest_support D

lemma localCore_cs (D : DCutoff) : HasCompactSupport (coreMean D (localTest D)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:R3) 3) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases h : 1/2 < ‖y‖
  · exact mul_eq_zero_of_right _ (D.support _ h)
  have ht := norm_add_le (x-y) y
  rw [sub_add_cancel] at ht
  exact mul_eq_zero_of_left (slice_zero D (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1) _ (by linarith)) _

lemma localCore_nn (D : DCutoff) (x : R3) : 0 ≤ coreMean D (localTest D) x :=
  integral_nonneg fun _ => mul_nonneg (core_nn ..) (D.nonneg _)

def localFourth (D : DCutoff) := ∫ x, coreMean D (localTest D) x ^ 4

lemma localFourth_pos (hD : ∃ x, D.g x ≠ 0) : 0 < localFourth D := by
  obtain ⟨z,hz⟩ := hD
  have hc : Continuous (Initial.core D) := Cov141.PU_cont (by norm_num) D.u_cont _ _
  have hm : 0 < coreMean D (localTest D) z := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((hc.comp (continuous_const.sub continuous_id)).mul D.smooth.continuous)
      (localTest_support D).mul_left (fun y => mul_nonneg (core_nn D _) (D.nonneg y))
      (x := z) ?_
    rw [sub_self]
    exact mul_ne_zero (core_strict ⟨z,hz⟩).ne' hz
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ((core_cont D (localTest D)).pow 4) (power_cpt (localCore_cs D) (by decide : 4 ≠ 0))
    (fun x => by positivity) (pow_ne_zero _ hm.ne')

def fullMean (_A : D.Dynamics P ε) (n m : ℕ) (x : R3) :=
  ∫ y, D.P (scalingDimension ε) ((P.L:ℝ)^m)⁻¹ ((P.L:ℝ)^n) (x-y) * localTest D y

lemma full_cont (A : D.Dynamics P ε) (n m : ℕ) : Continuous (fullMean A n m) := by
  have ha := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) m)
  have hab := (inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le (n := m))).trans
    (one_le_pow₀ P.L1.le (n := n))
  let v := smear D (dim_lower A) ha hab (localTest D)
  have he : fullMean A n m = (v : E3 → ℝ) ∘ euclid.symm :=
    funext fun x => (smear_eq D _ _ _ _ x.ofLp).symm
  rw [he]; exact (sm_cont _).comp euclid.symm.continuous

lemma full_cs (A : D.Dynamics P ε) (n m : ℕ) : HasCompactSupport (fullMean A n m) := by
  have hp := pow_pos (zero_lt_one.trans P.L1) m
  have hab := (inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le (n := m))).trans
    (one_le_pow₀ P.L1.le (n := n))
  refine HasCompactSupport.intro (isCompact_closedBall (0:R3) (1+(P.L:ℝ)^m)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases h : 1 ≤ ‖y‖
  · exact mul_eq_zero_of_right _ (D.support y (by linarith))
  have ht := norm_add_le (x-y) y
  rw [sub_add_cancel] at ht
  refine mul_eq_zero_of_left (slice_zero D (inv_pos.mpr hp) hab _ ?_) _
  rw [← div_eq_inv_mul,le_div_iff₀ hp]
  linarith

lemma full_lower (A : D.Dynamics P ε) (hm : 1 ≤ m) (n : ℕ) (x : R3) :
    coreMean D (localTest D) x ≤ fullMean A n m x := by
  have hp := zero_lt_one.trans P.L1
  have hi := dim_lower A
  refine (probe_minor A (localTest_cpt D) (D.nonneg) n x).trans ?_
  have hc (s : ℝ) := (Cov141.PU_cont hi D.u_cont s ((P.L:ℝ)^n)).comp
    (continuous_const (y := x) |>.sub continuous_id)
  have hk (s : ℝ) := ((hc s).mul (localTest D).continuous).integrable_of_hasCompactSupport (μ := volume)
    (localTest_cpt D).mul_left
  refine integral_mono (hk _) (hk _) fun y => mul_le_mul_of_nonneg_right ?_ (D.nonneg y)
  have h₀ : (P.L:ℝ) ≤ (P.L:ℝ)^m := by simpa using pow_le_pow_right₀ P.L1.le hm
  refine intervalIntegral.integral_mono_interval (inv_anti₀ hp h₀) (full_slice P n)
    le_rfl ?_ ((Cov141.cont_int hi D.u_cont (x-y)).intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (Real.rpow_nonneg ((inv_pos.mpr (pow_pos hp m)).le.trans ht.1.le) _)
    (shell_nn D _)

def mainCoefficient (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) :=
  (A.input g μ n).g.re * ∫ x, fullMean A n m x ^ 4

def quarticFloor (D : DCutoff) (N : NoiseBasis ρ) := (N.lo / 2) * localFourth D

lemma quarticFloor_pos (hD : ∃ x, D.g x ≠ 0) (N : NoiseBasis ρ) : 0 < quarticFloor D N :=
  mul_pos (half_pos N.lo_pos) (localFourth_pos hD)

lemma Critical.g_lower (H : A.Critical g μ) (n : ℕ) :
    N.lo / 2 * ε ≤ (A.input g μ n).g.re := by
  have hg : ‖(A.input g μ n).g - (D.center P.L ε : ℂ)‖ ≤ D.center P.L ε / 2 :=
    (H.adm n).couplings.1
  have h := (Complex.abs_re_le_norm _).trans hg
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith [(abs_le.mp h).1,A.S.estimates.1]

theorem Critical.quartic_lower (H : A.Critical g μ) (hm : 1 ≤ m) (n : ℕ) :
    quarticFloor D N * ε ≤ mainCoefficient A g μ n m := by
  have hb : 0 ≤ localFourth D := integral_nonneg fun _ => by positivity
  have hi := ((full_cont A n m).pow 4).integrable_of_hasCompactSupport (μ := volume)
    (power_cpt (full_cs A n m) (by decide : 4 ≠ 0))
  have hu : localFourth D ≤ ∫ x, fullMean A n m x ^ 4 :=
    integral_mono (((core_cont D (localTest D)).pow 4).integrable_of_hasCompactSupport
      (power_cpt (localCore_cs D) (by decide : 4 ≠ 0))) hi fun x =>
      pow_le_pow_left₀ (localCore_nn _ _) (full_lower A hm n x) 4
  rw [quarticFloor,mul_right_comm]
  exact mul_le_mul (H.g_lower n) hu hb
    ((mul_nonneg (half_pos N.lo_pos).le A.S.small.range.1.le).trans (H.g_lower n))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
