import ConformalPhi4.WardGaussianPoint
import ConformalPhi4.WardWickAverage
import Mathlib.Probability.Moments.Tilted

/-! Tilting the actual shell by a compact source. The law at a
single point is translated by the source covariance. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.BMS.FluctuationLaw
open Flow Flow.FC Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {K₁ ε : ℝ} {σ L : ℕ} {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D)
  {j : E3 → ℝ} (hj : Ward1.BC j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}

lemma centered_mgf (hY : HasGaussianLaw Y μ) (h₀ : ∫ x, Y x ∂μ = 0) (t : ℝ) :
    mgf Y μ t = Real.exp (Var[Y;μ]*t^2/2) := by
  have h := hY.map_eq_gaussianReal
  rw [h₀] at h
  rw [mgf_gaussianReal h,zero_mul,zero_add,Real.coe_toNNReal _ (variance_nonneg _ _)]

def meanShift (D : CovarianceData K₁ σ L ε) (j : E3 → ℝ) (x : E3) :=
  ∫ y, j y * (D.Γ : E3 → ℝ) (x-y)

include hj in
lemma tilted_mgf (x : E3) (t : ℝ) :
    mgf (fun ζ : Sm => (ζ : E3 → ℝ) x) (M.P.tilted (smearSource j)) t =
      mgf (fun ζ : Sm => (ζ : E3 → ℝ) x + meanShift D j x) M.P t := by
  have := M.probability
  let X := smearSource j
  let Y := fun ζ : Sm => (ζ : E3 → ℝ) x
  let Z := fun ζ => X ζ + t*Y ζ
  obtain ⟨hX,h₀,_⟩ := M.smearSource_gaussian hj
  have hY := M.gaussian.hasGaussianLaw_eval x
  obtain ⟨hZ,hz⟩ := M.joint_point hj x t
  have hcov : cov[X,Y; M.P] = meanShift D j x := by
    rw [covariance_comm,covariance_eq_sub hY.memLp_two hX.memLp_two,h₀,mul_zero,sub_zero]
    exact M.source_cov hj x
  have hvar : Var[Z;M.P] = Var[X;M.P] + 2*(t*meanShift D j x) + t^2*Var[Y;M.P] := by
    rw [variance_fun_add hX.memLp_two (hY.memLp_two.const_mul t),covariance_const_mul_right,
      variance_const_mul,hcov]
  have he : mgf Y (M.P.tilted X) t = mgf Z M.P 1 / mgf X M.P 1 := by
    rw [mgf,integral_tilted,mgf,mgf,← integral_div]
    simp only [one_mul,smul_eq_mul,Z,Real.exp_add,div_mul_eq_mul_div]
  change mgf Y (M.P.tilted X) t = mgf (fun ζ => Y ζ + meanShift D j x) M.P t
  rw [he,mgf_add_const,centered_mgf hZ hz,centered_mgf hX h₀,centered_mgf hY (M.centered x),
    ← Real.exp_sub,← Real.exp_add,hvar]
  congr 1; ring

include hj in
theorem tilted_point (x : E3) :
    (M.P.tilted (smearSource j)).map (fun ζ : Sm => (ζ : E3 → ℝ) x) =
    M.P.map (fun ζ : Sm => (ζ : E3 → ℝ) x + meanShift D j x) := by
  have := M.probability
  let Y := fun ζ : Sm => (ζ : E3 → ℝ) x
  let V := fun ζ => Y ζ + meanShift D j x
  have he : mgf V M.P = mgf Y (M.P.tilted (smearSource j)) :=
    funext fun t => (M.tilted_mgf hj x t).symm
  have h : integrableExpSet V M.P = Set.univ := by
    refine Set.eq_univ_of_forall fun t => mgf_pos_iff.mp ?_
    rw [show V = _ from (rfl : V = fun ζ => Y ζ + meanShift D j x),mgf_add_const,
      centered_mgf (M.gaussian.hasGaussianLaw_eval x) (M.centered x)]
    positivity
  have hc := eqOn_complexMGF_of_mgf he
  rw [h,interior_univ] at hc
  exact (Measure.ext_of_complexMGF_eq ((ev_meas_at x).add_const _).aemeasurable
    (ev_meas_at x).aemeasurable (funext fun z => hc (show z.re ∈ Set.univ from trivial))).symm

end
end ConformalPhi4.BMS.FluctuationLaw
