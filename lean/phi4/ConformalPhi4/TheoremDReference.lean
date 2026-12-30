import ConformalPhi4.TheoremDAutonomous
import ConformalPhi4.WardPlans

/-! §2, C6. Reduce only the auxiliary logarithmic estimate to support radius 1/2. -/
open MeasureTheory Set
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS

variable (D : DCutoff)

def halfBump : Sm := scl 1 2 D.bump

lemma half_compact {f : E3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f ((2:ℝ) • x)) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:E3)).mp hf.isCompact.isBounded
  refine HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  have hp := hr ht
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg zero_le_two] at hp
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  linarith [norm_nonneg x]

lemma halfBump_compact : Cs D.halfBump := by
  have h : (D.halfBump:E3 → ℝ) = fun x => (D.bump:E3 → ℝ) ((2:ℝ) • x) := by
    ext; rw [halfBump,scl_apply,one_mul]
  rw [Cs,h]; exact half_compact D.bump_compact

lemma spatial_half (f : E3 → ℝ) : (∫ x : E3, f ((2:ℝ) • x)) = (1/8) * ∫ x, f x := by
  rw [Measure.integral_comp_smul,smul_eq_mul]
  norm_num

lemma half_cv (x : E3) : Cov141.cv volume (D.halfBump : E3 → ℝ) x =
    (1/8) * (D.shell : E3 → ℝ) ((2:ℝ) • x) := by
  rw [shell,cvl_apply D.bump_compact,← spatial_half]
  unfold Cov141.cv halfBump
  simp only [scl_apply,smul_sub,one_mul]

theorem half_uok : ∃ K, Cov141.UOk (Cov141.cv volume (D.halfBump : E3 → ℝ)) K := by
  have hs : Cov141.cv volume (D.halfBump : E3 → ℝ) =
      (fun x => (1/8) * (D.shell : E3 → ℝ) ((2:ℝ) • x)) := funext D.half_cv
  have hc : HasCompactSupport (fun x => (D.shell : E3 → ℝ) ((2:ℝ) • x)) :=
    half_compact D.shell_compact
  rw [hs]
  refine ( Cov141.uOk_of_smooth (u := fun x => (1/8) * (D.shell : E3 → ℝ) ((2:ℝ) • x))
    (contDiff_const.mul (((sm D.shell).of_le (WithTop.coe_le_coe.mpr (show (4:ℕ∞) ≤ ⊤ from le_top))).comp
      (contDiff_const_smul (2:ℝ)))) hc.mul_left (fun x => ?_) (fun x hx => ?_)).imp (fun _ h => h.2)
  · simp only [smul_neg,shell_eq,map_neg]
    exact congrArg ((1/8:ℝ) * ·) (D.u_invariant (LinearIsometryEquiv.neg ℝ) _)
  · simp only [shell_eq,map_smul]
    rw [D.u_support _ ?_,mul_zero]
    rw [norm_smul,Real.norm_of_nonneg zero_le_two]
    have hn : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid x) i
    linarith

def refA (L ε : ℝ) := Cov141.referenceA volume ((3-ε)/2) (D.shell : E3 → ℝ) L

theorem refA_half (L ε : ℝ) :
    D.refA L ε = 512 * Cov141.referenceA volume ((3-ε)/2)
      (Cov141.cv volume (D.halfBump : E3 → ℝ)) L := by
  let p := (3-ε)/2
  let U := Cov141.PU p (D.shell : E3 → ℝ) 0 1
  have he (x : E3) : Cov141.PU p (Cov141.cv volume (D.halfBump : E3 → ℝ)) 0 1 x =
      (1/8) * U ((2:ℝ) • x) := by
    unfold U Cov141.PU
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [D.half_cv,smul_comm t (2:ℝ)]; ring
  let f := fun x => (L^p * U (L • x))^2 - (U x)^2
  have h (x : E3) : (L^p * Cov141.PU p (Cov141.cv volume (D.halfBump : E3 → ℝ)) 0 1 (L • x))^2 -
      (Cov141.PU p (Cov141.cv volume (D.halfBump : E3 → ℝ)) 0 1 x)^2 =
      (1/64) * f ((2:ℝ) • x) := by
    rw [he,he,smul_comm (2:ℝ) L]
    unfold f; ring
  unfold refA Cov141.referenceA
  unfold p at h
  simp_rw [h]
  rw [integral_const_mul,spatial_half]
  change 36 * (∫ x, f x) = _
  ring

variable {D} (hD : ∃ x, D.g x ≠ 0)
include hD

lemma positive_mass : 0 < ∫ x, D.g x := by
  obtain ⟨x,hx⟩ := hD
  have hc := HasCompactSupport.intro (f := D.g) (isCompact_closedBall 0 (1/2))
    fun x hx => D.support x (by simpa [Metric.mem_closedBall] using hx)
  exact integral_pos_of_integrable_nonneg_nonzero D.smooth.continuous
    (D.smooth.continuous.integrable_of_hasCompactSupport hc) D.nonneg hx

theorem refA_bounds :
    ∃ B > 0, ∀ (L ε : ℝ), 1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
      Real.log L / B ≤ D.refA L ε ∧ D.refA L ε ≤ B * Real.log L := by
  obtain ⟨K,hK⟩ := D.half_uok
  have hn (x) : 0 ≤ Cov141.cv volume (D.halfBump : E3 → ℝ) x := by
    rw [D.half_cv,D.shell_eq]
    exact mul_nonneg (by norm_num) (integral_nonneg fun y => mul_nonneg (D.nonneg _) (D.nonneg _))
  have h0 : 0 < Cov141.cv volume (D.halfBump : E3 → ℝ) 0 := by
    rw [D.half_cv,smul_zero,D.shell_eq,map_zero]
    apply mul_pos (by norm_num)
    simp only [u,zero_sub,even_g]
    obtain ⟨x,hx⟩ := hD
    have hc := HasCompactSupport.intro (f := D.g) (isCompact_closedBall 0 (1/2))
      fun x hx => D.support x (by simpa [Metric.mem_closedBall] using hx)
    have h := D.smooth.continuous.mul D.smooth.continuous
    exact integral_pos_of_integrable_nonneg_nonzero h
      (h.integrable_of_hasCompactSupport hc.mul_right) (fun _ => mul_self_nonneg _)
        (mul_ne_zero hx hx)
  obtain ⟨B,hB,h⟩ := Cov141.referenceA_log_bounds volume (by simp : Module.finrank ℝ E3 = 3)
    hK hn h0
  refine ⟨512*B,by positivity,fun L ε hL hε hε' he => ?_⟩
  obtain ⟨h₁,h₂⟩ := h L ε hL hε hε' he
  rw [D.refA_half]
  have h₃ := div_nonneg (Real.log_nonneg hL) hB.le
  constructor
  · refine (div_le_div_of_nonneg_left (Real.log_nonneg hL) hB
      (by linarith : B ≤ 512*B)).trans ?_
    linarith
  · linarith

end
end ConformalPhi4.Flow.FC.DCutoff
