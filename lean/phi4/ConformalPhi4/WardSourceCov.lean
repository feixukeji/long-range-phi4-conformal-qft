import ConformalPhi4.WardSourceLaw

/-! §9.4 的积分外源、协方差及两种带权界。 -/

open MeasureTheory ProbabilityTheory Finset Filter
namespace ConformalPhi4.BMS
open Flow Flow.FC Source Tiling
open Ward1 (BC UM)
noncomputable section

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ} {σ L : ℕ} {hσ : 2 ≤ σ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {j : E3 → ℝ}

namespace FluctuationLaw

variable (M)

/-- 均匀点矩。 -/
lemma field_um : UM M.P fun ζ x => (ζ : E3 → ℝ) x := by
  have := M.probability
  refine UM.gauss joint_meas (fun y => M.gaussian.hasGaussianLaw_eval y)
    M.centered (c := (D.Γ : E3 → ℝ) 0) fun y => ?_
  exact le_of_eq (by simpa only [pow_two,sub_self] using M.covariance y y)

lemma source_cov (hj : BC j) (x : E3) :
    ∫ ζ, (ζ : E3 → ℝ) x * smearSource j ζ ∂M.P =
      ∫ y, j y * (D.Γ : E3 → ℝ) (x-y) := by
  have := M.probability
  have ha : UM M.P (fun ζ _ => (ζ : E3 → ℝ) x) :=
    UM.gauss ((ev_meas_at x).comp measurable_fst)
      (fun _ => M.gaussian.hasGaussianLaw_eval x) (fun _ => M.centered x)
      (c := ∫ ζ, ((ζ : E3 → ℝ) x)^2 ∂M.P) (fun _ => le_rfl)
  have he := (ha.mul M.field_um).swap hj
  simp only [M.covariance] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [smearSource,← integral_const_mul,mul_left_comm]

theorem source_variance (hj : BC j) :
    Var[smearSource j;M.P] = ∫ x, j x * ∫ y, j y * (D.Γ : E3 → ℝ) (x-y) := by
  have := M.probability
  obtain ⟨hg,hz,_⟩ := M.smearSource_gaussian hj
  have hm : Measurable (smearSource j) := by
    have h : Measurable (fun q : Sm × E3 => j q.2 * (q.1 : E3 → ℝ) q.2) :=
      (hj.meas.comp measurable_snd).mul joint_meas
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have ha : UM M.P (fun ζ _ => smearSource j ζ) :=
    UM.gauss (hm.comp measurable_fst) (fun _ => hg) (fun _ => hz)
      (c := ∫ ζ, (smearSource j ζ)^2 ∂M.P) (fun _ => le_rfl)
  have he := (M.field_um.mul ha).swap hj
  simp only [M.source_cov hj] at he
  rw [variance_eq_integral hg.aemeasurable,hz]
  refine Eq.trans ?_ he
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [sub_zero,pow_two]
  change smearSource j ζ * smearSource j ζ = ∫ x, j x * ((ζ : E3 → ℝ) x * smearSource j ζ)
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  rfl

end FluctuationLaw

open FluctuationLaw

/-- 对 ‖j‖₁ ≤ T，外源差为一阶，偶部差为二阶。两式的常数在选源 j 之前确定。 -/
theorem LocalEstimates.source_l1
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    {i : ℕ} {Z : Finset Blk} (hz : ∀ z ∈ Z, z.lev = i) (φ : Field σ hσ Z)
    (hj : BC j) {T : ℝ} (ht : ∫ x, |j x| ≤ T) :
    let R := fun ζ => jointReg (κ/2) (fluctuationStrength L e κ'/2) (restrictSmooth σ hσ Z ζ) φ
    let a := Real.exp (K₁*T^2) * K₁
    let b := Real.sqrt (2 ^ Z.card * largeReg (3*κ) φ)
    let θ := ∫ x, |j x|
    let X := smearSource j
    Integrable (fun ζ => |err M.P X 1 ζ| * R ζ) M.P ∧
    (∫ ζ, |err M.P X 1 ζ| * R ζ ∂M.P) ≤ Real.sqrt a * θ * b ∧
    Integrable (fun ζ => |evenErr M.P X ζ| * R ζ) M.P ∧
    (∫ ζ, |evenErr M.P X ζ| * R ζ ∂M.P) ≤ a * θ^2 * b := by
  intro R a b θ X
  have ht₀ : 0 ≤ θ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hg,h₀,hv⟩ := M.smearSource_gaussian hj
  have hγ := (abs_nonneg _).trans (M.kernel_bound 0 0)
  have hk := hγ.trans D.gammaOrigin
  have h₁ : Var[X;M.P] ≤ K₁*θ^2 := hv.trans
    (mul_le_mul_of_nonneg_right D.gammaOrigin (sq_nonneg _))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht 2) hk)
  obtain ⟨hi,hb,hi',hb'⟩ := H.source_weight hz φ hg h₀ h₂
  have h₃ : Real.exp (K₁*T^2) * Var[X;M.P] ≤ a * θ^2 := by
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
  refine ⟨hi,hb.trans ?_,hi',hb'.trans (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _))⟩
  refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt h₃).trans_eq ?_) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (show 0 ≤ a from mul_nonneg (Real.exp_pos _).le hk),Real.sqrt_sq ht₀]

end
end ConformalPhi4.BMS
