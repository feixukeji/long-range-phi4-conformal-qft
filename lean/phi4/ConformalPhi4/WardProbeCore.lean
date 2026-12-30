import ConformalPhi4.WardProbeMean

/-! Lower bounds from the same small shell for both powers of
the Gaussian mean, independent of the test scale and epsilon. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}

def coreMean (D : DCutoff) (f : Test) (x : R3) :=
  ∫ y, core D (x-y) * f y

lemma core_cont (D : DCutoff) (f : Test) : Continuous (coreMean D f) := by
  let h := smear D (by norm_num : (1:ℝ) ≤ 2*(3/4))
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2 ≤ 1) f
  have he : coreMean D f = (h:E3 → ℝ) ∘ euclid.symm :=
    funext fun x => (smear_eq D _ _ _ f x.ofLp).symm
  rw [he]; exact (sm_cont h).comp euclid.symm.continuous

lemma core_pos (hD : ∃ x, D.g x ≠ 0) :
    0 < coreMean D (shellTest D) 0 := by
  have h₀ : 0 < shellTest D 0 := shell_strict hD
  have hc : Continuous (core D) :=
    Cov141.PU_cont (by norm_num) D.u_cont _ _
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ((hc.comp (continuous_const.sub continuous_id)).mul D.u_cont)
    (shell_supported D).mul_left (fun y => mul_nonneg (core_nn D _) (shell_nn D _))
    (x := (0:R3)) ?_
  simpa using mul_ne_zero (core_strict hD).ne' h₀.ne'

lemma core_cpt (D : DCutoff) : HasCompactSupport (coreMean D (shellTest D)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:R3) 3) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases h : 1 ≤ ‖y‖
  · exact mul_eq_zero_of_right _ (D.u_support y h)
  have h₁ := norm_add_le (x-y) y
  rw [sub_add_cancel] at h₁
  exact mul_eq_zero_of_left (slice_zero D (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1) (x-y) (by linarith)) _

def basePower (D : DCutoff) (p : ℕ) :=
  ∫ x, coreMean D (shellTest D) x ^ p

lemma power_cpt {f : R3 → ℝ} (hf : HasCompactSupport f) {p : ℕ} (hp : p ≠ 0) :
    HasCompactSupport (fun x => f x ^ p) := by
  exact HasCompactSupport.intro hf.isCompact fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx,zero_pow hp]

lemma core_nonneg (D : DCutoff) (x : R3) : 0 ≤ coreMean D (shellTest D) x :=
  integral_nonneg fun _ => mul_nonneg (core_nn _ _) (shell_nn _ _)

lemma basePower_pos (hD : ∃ x, D.g x ≠ 0) {p : ℕ} (hp : p ≠ 0) : 0 < basePower D p :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ((core_cont _ _).pow p)
    (power_cpt (core_cpt _) hp) (fun x => pow_nonneg (core_nonneg _ x) _) (pow_ne_zero p (core_pos hD).ne')

lemma shellTest_cpt (D : DCutoff) : HasCompactSupport (shellTest D) := shell_supported D

variable (A)
lemma probe_integrable (hf : HasCompactSupport f) (n : ℕ) {p : ℕ} (hp : p ≠ 0) :
    Integrable (fun x => probeMean A f n x ^ p) := by
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall 0
  exact ((probe_cont A f n).pow p).integrable_of_hasCompactSupport
    (power_cpt (probe_cpt A hR n) hp)

lemma basePower_le (n : ℕ) {p : ℕ} (hp : p ≠ 0) :
    basePower D p ≤ ∫ x, probeMean A (shellTest D) n x ^ p :=
  integral_mono (((core_cont _ _).pow p).integrable_of_hasCompactSupport
    (power_cpt (core_cpt _) hp)) (probe_integrable A (shellTest_cpt _) n hp) fun x =>
      pow_le_pow_left₀ (core_nonneg _ x)
        (probe_minor A (shellTest_cpt D) (shell_nn D) n x) p

def secondCap (D : DCutoff) (P : Plan N) (R M : ℝ) :=
  volume.real (Metric.closedBall (0:R3) (R+P.L)) * amplitudeBound D P M ^ 2

lemma second_le (hf : BoundedTest R M f) (n : ℕ) :
    (∫ x, probeMean A f n x ^ 2) ≤ secondCap D P R M := by
  let S := Metric.closedBall (0:R3) (R+P.L)
  have h (x) (hx : x ∉ S) : probeMean A f n x ^ 2 = 0 := by
    rw [probe_support A hf.1 n (le_of_not_ge (by simpa [S,Metric.mem_closedBall] using hx))]
    norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  have hint : IntegrableOn (fun _ => amplitudeBound D P M ^ 2) S :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  refine (integral_mono (probe_integrable A hf.compact n (by decide : 2 ≠ 0)).integrableOn
    hint (fun x => ?_)).trans_eq ?_
  · exact sq_le_sq.mpr ((probe_small A hf n x).trans (le_abs_self _))
  rw [setIntegral_const,smul_eq_mul]; rfl

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
