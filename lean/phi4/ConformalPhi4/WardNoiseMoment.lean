import ConformalPhi4.WardNoiseReg
import ConformalPhi4.WardSourceParity

/-! The two source sizes and the exact centering on the Gaussian law. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  (hc : InCouplingRange A gbar (1/6) u.g u.m)

open Source FluctuationLaw
variable {j : E3 → ℝ} {R : ℝ}

def sourcePrice (K R : ℝ) := Real.exp (K*R^2) * K

theorem source_noise (M : FluctuationLaw D) (hj : Ward1.BC j) (ht : (∫ x, |j x|) ≤ R) :
    let x := smearSource j
    let t := ∫ y, |j y|
    let q := sourcePrice K₁ R
    Noise M.P (err M.P x 1) (Real.sqrt q * t) ∧
    Noise M.P (evenErr M.P x) (q * t^2) := by
  intro x t q
  have := M.probability
  have hm : 0 ≤ t := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hg,h₀,hv⟩ := M.smearSource_gaussian hj
  have hγ := (abs_nonneg _).trans (M.kernel_bound 0 0)
  have hk := hγ.trans D.gammaOrigin
  have h₁ : Var[x;M.P] ≤ K₁ * t^2 := hv.trans
    (mul_le_mul_of_nonneg_right D.gammaOrigin (sq_nonneg _))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm ht 2) hk)
  have h₃ : Real.exp (K₁*R^2) * Var[x;M.P] ≤ q * t^2 := by
    unfold q sourcePrice; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
  obtain ⟨ha,hb⟩ := square_bounds hg h₀ h₂
  have hq : 0 ≤ q := mul_nonneg (Real.exp_pos _).le hk
  refine ⟨⟨M.err_measurable hj _,err_memLp hg h₀ 1,by positivity,?_⟩,
    ⟨?_,?_,by positivity,hb.trans (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (variance_nonneg _ _)) h₃ 2)⟩⟩
  · rw [mul_pow,Real.sq_sqrt hq]
    exact ha.trans h₃
  · exact ((M.err_measurable hj 1).add (M.err_measurable hj (-1))).div_const _
  · have h := ((err_memLp hg h₀ 1).add (err_memLp hg h₀ (-1))).const_mul (2:ℝ)⁻¹
    unfold evenErr x; simpa only [div_eq_inv_mul,Pi.add_apply] using h

lemma Noise.reverse {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b) :
    Noise M.P (fun ζ => r (-ζ)) b := by
  have hm : MeasurePreserving (fun ζ : Sm => -ζ) M.P M.P := ⟨measurable_neg,M.neg_invariant⟩
  refine ⟨hr.meas.comp measurable_neg,hr.mem.comp_measurePreserving hm,hr.nn,?_⟩
  have he := integral_map_equiv (μ := M.P) (MeasurableEquiv.neg Sm) (fun ζ => (r ζ)^2)
  change (∫ ζ, (r ζ)^2 ∂M.P.map (fun ζ => -ζ)) = _ at he
  rw [M.neg_invariant] at he
  exact he.symm.trans_le hr.sq

theorem source_centered (M : FluctuationLaw D) (hj : Ward1.BC j) :
    ∫ ζ, (err M.P (smearSource j) 1 ζ : ℂ) ∂M.P = 0 := by
  have := M.probability
  obtain ⟨hg,h₀,_⟩ := M.smearSource_gaussian hj
  obtain ⟨hi,he⟩ := factor_mean hg h₀ 1
  rw [integral_complex_ofReal]
  simp only [err,integral_sub hi (integrable_const _),he,integral_const,
    probReal_univ,one_smul,sub_self,Complex.ofReal_zero]

end
end ConformalPhi4.BMS.Joint
