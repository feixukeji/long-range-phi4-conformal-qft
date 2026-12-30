import ConformalPhi4.WardSourceParity

/-! 引理 9.4 的单个活动度涨落积分，外源用 L¹ 计量。 -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ConformalPhi4.BMS.LocalEstimates
open Flow Flow.FC Source Tiling JetN FluctuationLaw
noncomputable section

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ} {σ L : ℕ} {hσ : 2 ≤ σ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {Z : Finset Blk} {j : E3 → ℝ}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  {i : ℕ} (hz : ∀ z ∈ Z, z.lev = i) (K : Activity σ hσ Z) {h B : ℝ} (hh : 0 < h)
  (hB : 0 ≤ B) (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)

include H hz hh hB hK

theorem changeSource_eq (hj : Ward1.BC j) (φ : Field σ hσ Z) :
    M.changeSource j K 1 φ =
      (∫ ζ, (Real.exp (smearSource j ζ - (∫ x, j x * ∫ y, j y * (D.Γ : E3 → ℝ) (x-y))/2) : ℂ) *
        K (restrictSmooth σ hσ Z ζ + φ) ∂M.P) -
      ∫ ζ, K (restrictSmooth σ hσ Z ζ + φ) ∂M.P := by
  have := M.probability
  have hi := H.change_integrable hz K hh hB hK hj 1 φ
  have ht : Integrable (fun ζ => K (restrictSmooth σ hσ Z ζ + φ)) M.P := by
    have h := H.weighted_reg hz (memLp_const (μ := M.P) (p := 2) (1:ℝ)) φ
    refine (h.1.const_mul B).mono' (K.shift_measurable φ).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    have h₁ := K.line_bound hh hB hK (restrictSmooth σ hσ Z ζ + φ) 0
      (by rw [map_zero]; exact hh.le) 0
    simpa only [smul_zero,add_zero,abs_one,one_mul,Activity.shift] using
      (norm_le_Jn _ _ _).trans h₁
  rw [← M.source_variance hj,eq_sub_iff_add_eq,changeSource,← integral_add hi ht]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [err,factor,one_mul,one_pow,mul_one,Complex.ofReal_sub,Complex.ofReal_one]
  ring

/-- 源平均之差与其同奇偶投影的九阶方向界。 -/
theorem source_jet (hk : 0 ≤ κ) (hj : Ward1.BC j) {T : ℝ} (ht : ∫ x, |j x| ≤ T)
    (φ f : Field σ hσ Z) (hf : directionNorm σ hσ Z f ≤ h) :
    let a := Real.exp (K₁*T^2) * K₁
    let b := Real.sqrt (2 ^ Z.card * largeReg (2*κ) φ)
    let θ := ∫ x, |j x|
    let J := M.changeSource j K 1
    Jn 9 (fun t : ℝ => J (φ+t • f)) 0 ≤ B * (Real.sqrt a * θ * b) ∧
    ∀ s : ℂ, (∀ ψ, s * K (-ψ) = K ψ) →
      Jn 9 (fun t : ℝ => (J (φ+t • f) + s * J (-(φ+t • f))) / 2) 0 ≤ B * (a * θ^2 * b) := by
  have := M.probability
  intro a b θ J
  let X := smearSource j
  obtain ⟨hg,h₀,hv⟩ := M.smearSource_gaussian hj
  have ht₀ : 0 ≤ θ := integral_nonneg fun _ => abs_nonneg _
  have hk' := ((abs_nonneg _).trans (M.kernel_bound 0 0)).trans D.gammaOrigin
  have hv' : Var[X;M.P] ≤ K₁*θ^2 := hv.trans
    (mul_le_mul_of_nonneg_right D.gammaOrigin (sq_nonneg _))
  have hvT := hv'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht 2) hk')
  have h₁ : Real.exp (K₁*T^2) * Var[X;M.P] ≤ a * θ^2 := by
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le
  have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le hk'
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  obtain ⟨hu,hv₂⟩ := square_bounds hg h₀ hvT
  constructor
  · refine (H.weighted_jet hk hz K hh hB hK (M.err_measurable hj 1) (err_memLp hg h₀ 1) φ f hf).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hb) hB)
    exact (Real.sqrt_le_sqrt (hu.trans h₁)).trans_eq
      (by rw [Real.sqrt_mul ha,Real.sqrt_sq ht₀])
  · intro s hs
    have hm : Measurable (evenErr M.P X) := ((M.err_measurable hj 1).add
      (M.err_measurable hj (-1))).div_const _
    have hi : MemLp (evenErr M.P X) 2 M.P := by
      have hh' := ((err_memLp hg h₀ 1).add (err_memLp hg h₀ (-1))).const_mul (2:ℝ)⁻¹
      unfold evenErr
      simpa only [div_eq_inv_mul,Pi.add_apply] using hh'
    have hq := H.same_parity hz K hh hB hK hj hs
    unfold J
    simp_rw [hq]
    refine (H.weighted_jet hk hz K hh hB hK hm hi φ f hf).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hb) hB)
    refine (Real.sqrt_le_sqrt hv₂).trans ?_
    rw [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (variance_nonneg _ _))]
    exact h₁

end
end ConformalPhi4.BMS.LocalEstimates
