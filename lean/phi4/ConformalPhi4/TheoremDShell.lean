import ConformalPhi4.TheoremDNoise
import ConformalPhi4.RieszS
import ConformalPhi4.PremiseCovarianceData
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! §2.2. Full covariance and autonomous shell in canonical block coordinates. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS

variable (D : DCutoff)

def shell : Sm := cvl D.bump D.bump

lemma shell_eq (x : E3) : (D.shell : E3 → ℝ) x = D.u (euclid x) := by
  rw [shell,cvl_apply D.bump_compact,← int_R3]
  rfl

theorem u_invariant (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : D.u (A x) = D.u x := by
  unfold u
  rw [← A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only
    rw [← map_sub,D.radial,D.radial])

theorem u_support (x : R3) (hx : 1 ≤ ‖x‖) : D.u x = 0 := by
  have hg : ∀ y, 1/2 ≤ ‖y‖ → D.g y = 0 := by
    have h : Function.support D.g ⊆ Metric.closedBall (0:R3) (1/2) := by
      intro y hy
      rw [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun e => hy (D.support _ e)
    have hi := (isOpen_ne_fun D.smooth.continuous (continuous_const (y := (0:ℝ)))).subset_interior_iff.mpr h
    rw [interior_closedBall'] at hi
    intro y hy
    by_contra hn
    exact (not_lt_of_ge hy) (by simpa [Metric.mem_ball] using hi hn)
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun z => ?_
  change D.g z * D.g (x-z) = 0
  by_cases h : 1/2 ≤ ‖z‖
  · rw [hg z h,zero_mul]
  · have h'' := norm_add_le z (x-z)
    rw [add_sub_cancel] at h''
    rw [hg (x-z) (by linarith),mul_zero]

lemma shell_compact : Cs D.shell := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => ?_
  rw [D.shell_eq]
  apply D.u_support
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact hx.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => PiLp.norm_apply_le (euclid x) i)

lemma P_invariant (Δ s t : ℝ) (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    D.P Δ s t (A x) = D.P Δ s t x := by
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← map_smul,D.u_invariant]

lemma P_support (Δ s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (x : R3) (hx : 1 ≤ s * ‖x‖) :
    D.P Δ s 1 x = 0 := by
  rw [P,Cov141.PU,intervalIntegral.integral_of_le hs₁]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change r^(2*Δ-1)*D.u (r • x) = 0
  rw [D.u_support _ ?_,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (hs.trans hr.1.le)]
  exact hx.trans (mul_le_mul_of_nonneg_right hr.1.le (norm_nonneg _))

def supD (l : List (Fin 3)) := CD.supAbs (pw l D.shell)

lemma supD_nonneg (l) : 0 ≤ D.supD l := CD.supAbs_nonneg (pw_cpt D.shell_compact l)

def shellSlice (p s t : ℝ) : Sm :=
  if t ∈ Ioc s 1 then scl (t^(p-1)) t D.shell else 0

theorem slice_formula (p s : ℝ) (l : List (Fin 3)) (x : E3) (t : ℝ) :
    (pw l (D.shellSlice p s t) : E3 → ℝ) x =
      (Ioc s 1).indicator (fun r => r^(p-1) * r^l.length * (pw l D.shell : E3 → ℝ) (r • x)) t := by
  unfold shellSlice
  by_cases h : t ∈ Ioc s 1
  · rw [if_pos h,indicator_of_mem h,pw_scl,scl_apply]
  · rw [if_neg h,indicator_of_notMem h,map_zero]; rfl

variable {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s)
include hp hs

lemma slice_bound (l : List (Fin 3)) (x : E3) {r : ℝ} (hr : r ∈ Ioc s 1) :
    |r^(p-1) * r^l.length * (pw l D.shell : E3 → ℝ) (r • x)| ≤ D.supD l := by
  have ht := hs.trans hr.1.le
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^(p-1)*r^l.length)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀
    (Real.rpow_le_one ht hr.2 (by linarith)) (by positivity) (pow_le_one₀ ht hr.2))).trans
      (CD.le_supAbs (pw_cpt D.shell_compact l) _)

theorem shell_dm : Dm (volume.restrict (Ioc s 1)) (D.shellSlice p s)
    (fun l _ => D.supD l) where
  meas l x := by
    simp only [slice_formula]
    exact (((measurable_id.pow_const _).mul (measurable_id.pow_const _)).mul
      ((sm_cont _).measurable.comp (measurable_id.smul measurable_const))).indicator measurableSet_Ioc
  dom _ := memLp_const _
  bd l t x := by
    rw [slice_formula]
    by_cases h : t ∈ Ioc s 1
    · rw [indicator_of_mem h]; exact D.slice_bound hp hs l x h
    · rw [indicator_of_notMem h,abs_zero]; exact D.supD_nonneg l

def shellIntegral (D : DCutoff) {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) : Sm :=
  (D.shell_dm hp hs).sup (memLp_const (1:ℝ)).toLp []

theorem shell_deriv (l : List (Fin 3)) (x : E3) :
    (pw l (D.shellIntegral hp hs) : E3 → ℝ) x =
      ∫ r in Ioc s 1, r^(p-1) * r^l.length * (pw l D.shell : E3 → ℝ) (r • x) := by
  rw [shellIntegral,Dm.pw_sup,Dm.sup_apply]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [one_mul,slice_formula,indicator_of_mem hr]

theorem shell_value (hs₁ : s ≤ 1) (x : E3) :
    (D.shellIntegral hp hs : E3 → ℝ) x = Cov141.PU p D.u s 1 (euclid x) := by
  rw [← pw_nil (D.shellIntegral hp hs),D.shell_deriv,Cov141.PU,intervalIntegral.integral_of_le hs₁]
  simp only [List.length_nil,pow_zero,mul_one,pw_nil,shell_eq,map_smul]

theorem shell_bound (hs₁ : s ≤ 1) (l : List (Fin 3)) (x : E3) :
    |(pw l (D.shellIntegral hp hs) : E3 → ℝ) x| ≤ D.supD l := by
  rw [D.shell_deriv,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := D.supD l) (by simp)
    (fun r hr => by rw [Real.norm_eq_abs]; exact D.slice_bound hp hs l x hr)).trans ?_
  rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hs₁)]
  exact mul_le_of_le_one_right (D.supD_nonneg l) (by linarith)

end
end ConformalPhi4.Flow.FC.DCutoff
