import ConformalPhi4.WardSourceApprox
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! 真实光滑涨落场上的连续源。用特征函数传递有限点的方差上界。 -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.BMS.FluctuationLaw
open Flow Flow.FC
noncomputable section

private theorem limit_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {X : Ω → ℝ} {B : ℝ}
    (hm : ∀ n, Measurable (Y n)) (hg : ∀ n, HasGaussianLaw (Y n) μ)
    (hz : ∀ n, ∫ ω, Y n ω ∂μ = 0) (hv : ∀ n, Var[Y n;μ] ≤ B)
    (ht : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) :
    HasGaussianLaw X μ ∧ (∫ ω, X ω ∂μ = 0) ∧ Var[X;μ] ≤ B := by
  have hmX : Measurable X := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have := Measure.isProbabilityMeasure_map (μ := μ) hmX.aemeasurable
  obtain ⟨v,hv',k,hk,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => Var[Y n;μ]) (fun n => ⟨variance_nonneg _ _,hv n⟩)
  have he : μ.map X = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    let z := fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)
    have hc : Continuous z := by unfold z; fun_prop
    have hbound (x : ℝ) : ‖z x‖ ≤ 1 := by
      unfold z
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have hdt : Tendsto (fun n => ∫ ω, z (Y (k n) ω) ∂μ) atTop (𝓝 (∫ ω, z (X ω) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => (hc.measurable.comp (hm (k n))).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun ω => hbound _)
        (ae_of_all _ fun ω => (hc.tendsto _).comp ((ht ω).comp hk.tendsto_atTop))
    let F := fun u : ℝ => charFun (gaussianReal 0 u.toNNReal) t
    have hf : Continuous F := by
      unfold F
      simp_rw [charFun_gaussianReal]
      fun_prop
    have eq (n) : F (Var[Y (k n);μ]) = ∫ ω, z (Y (k n) ω) ∂μ := by
      have h := (hg (k n)).map_eq_gaussianReal
      rw [hz] at h
      unfold F
      rw [← h,charFun_apply_real,integral_map (hm _).aemeasurable (by fun_prop)]
    rw [charFun_apply_real,integral_map hmX.aemeasurable (by fun_prop)]
    exact tendsto_nhds_unique hdt (((hf.tendsto v).comp hlim).congr eq)
  refine ⟨⟨by rw [he]; infer_instance⟩,?_,?_⟩
  · have he' : ∫ x, x ∂(μ.map X) = 0 := by rw [he,integral_id_gaussianReal]
    rwa [integral_map hmX.aemeasurable (by fun_prop)] at he'
  · rw [← variance_id_map hmX.aemeasurable,he,variance_id_gaussianReal,Real.coe_toNNReal _ hv'.1]
    exact hv'.2

variable {K₁ ε : ℝ} {σ L : ℕ} {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D)

/-- §9.4 的 ζ(j) 是中心高斯变量，方差不超过 Γ(0) ‖j‖₁²。 -/
theorem smearSource_gaussian {j : E3 → ℝ} (hj : Ward1.BC j) :
    HasGaussianLaw (smearSource j) M.P ∧ (∫ ζ, smearSource j ζ ∂M.P = 0) ∧
      Var[smearSource j; M.P] ≤ (D.Γ : E3 → ℝ) 0 * (∫ x, |j x|)^2 := by
  have := M.probability
  obtain ⟨S,c,hc,ht⟩ := exists_samples hj
  refine limit_gaussian (Y := fun n => sample (S n) (c n)) ?_ (fun n => M.sample_gaussian _ _)
    (fun n => M.sample_centered _ _) ?_ ht
  · exact fun n => Finset.measurable_sum _ fun x _ => (ev_meas_at x).const_mul _
  · intro n
    have hp := (abs_nonneg _).trans (M.kernel_bound 0 0)
    exact (M.sample_variance_le _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hc n) 2) hp)

end
end ConformalPhi4.BMS.FluctuationLaw
