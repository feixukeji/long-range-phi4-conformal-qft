import ConformalPhi4.BMSEstimates
import ConformalPhi4.PremiseCritical

/-! B12 的两种余项范数在 B13 的加权坐标中的合并。 -/

open scoped ENNReal
open MeasureTheory Filter Topology

namespace ConformalPhi4.BMS

/-- 用同一个预算控制 B13 记号中的两种余项范数。交叉项的系数含 ε²。 -/
theorem weighted_rem_step {E q z R k f f' t t' S S' : ℝ≥0∞}
    (hf : E * f ≤ R) (ht : t ≤ R)
    (h₁ : f' ≤ q * f + S) (h₂ : t' ≤ q * (t + z * f) + S')
    (hz : q * z ≤ k * E) (hbudget : (q + k) * R + max (E * S) S' ≤ R) :
    max (E * f') t' ≤ R := by
  apply max_le
  · calc
      E * f' ≤ E * (q * f + S) := mul_le_mul_of_nonneg_left h₁ zero_le
      _ = q * (E * f) + E * S := by rw [mul_add, mul_left_comm E q]
      _ ≤ q * R + E * S := add_le_add (mul_le_mul_of_nonneg_left hf zero_le) le_rfl
      _ ≤ (q + k) * R + max (E * S) S' := by
        exact add_le_add (mul_le_mul_of_nonneg_right (le_self_add) zero_le) (le_max_left _ _)
      _ ≤ R := hbudget
  · calc
      t' ≤ q * (t + z * f) + S' := h₂
      _ = q * t + (q * z) * f + S' := by rw [mul_add, mul_assoc]
      _ ≤ q * R + (k * E) * f + S' := by gcongr
      _ = q * R + k * (E * f) + S' := by rw [mul_assoc]
      _ ≤ q * R + k * R + S' := by gcongr
      _ = (q + k) * R + S' := by rw [add_mul]
      _ ≤ (q + k) * R + max (E * S) S' := add_le_add le_rfl (le_max_right _ _)
      _ ≤ R := hbudget

variable {K₁ K₀ Cₗ A Rmax κ κ' c cₗ extractSmall extractRadius : ℝ}
  {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {ε gbar p η δ : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

/-- B12 的原始估计给出乘 ε² 后的整体余项界，标量预算独立给定。 -/
theorem StepEstimates.weightedRemainders
    (H : StepEstimates K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius σ L hσ hL
      ε gbar p η D M)
    (u : StepInput σ hσ) (v : WeightedKernels) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 6)
    (hu : InStepRange L A A κ c ε gbar δ η u) (hv : CovarianceKernels L ε D.cov v)
    (R k : ℝ≥0∞) :
    let E := ENNReal.ofReal (ε ^ 2)
    let q := ENNReal.ofReal (K₀ * (L : ℝ) ^ (-(1 - ε) / 2))
    let z := ENNReal.ofReal (Cₗ * gbar ^ (9 / 4 : ℝ))
    let S := ENNReal.ofReal (Cₗ * gbar ^ (3 / 4 : ℝ))
    let S' := ENNReal.ofReal (Cₗ * gbar ^ (11 / 4 : ℝ))
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    E * globalFieldNorm L 0 0 h κ u.R ≤ R →
    globalZeroNorm L 0 0 hstar u.R ≤ R →
    q * z ≤ k * E → (q + k) * R + max (E * S) S' ≤ R →
    let u' := concreteStep L hL (scalingDimension ε) D.cov M.P id v u
    max (E * globalFieldNorm L 1 0 h κ u'.R) (globalZeroNorm L 1 0 hstar u'.R) ≤ R := by
  dsimp only
  intro hf ht hz hb
  have h := H.stepRemainders δ u v hδ hδ' hu hv
  exact weighted_rem_step hf ht h.1 h.2 hz hb


/-- The quartic coordinate of B12 in coordinates centered at the reference fixed point. -/
theorem concreteStep_centered_quartic (u : StepInput σ hσ) (v : WeightedKernels) (aRef : ℝ)
    (hfix : (L : ℝ) ^ ε - 1 = ((L : ℝ) ^ ε) ^ 2 * aRef * gbar) :
    let lam : ℂ := ((L : ℝ) ^ ε : ℝ)
    let dg := u.g - (gbar : ℂ)
    let aR := stepRCoef L ε D.cov M.P u
    let a := 36 * (∫ y, covariancePower L (scalingDimension ε) D.cov 2 y : ℝ)
    let α₄ : ℂ := lam * ∑ X ∈ Flow.sm L Flow.FSp.Δ₀, aR X 0
    (concreteStep L hL (scalingDimension ε) D.cov M.P id v u).g - (gbar : ℂ) =
      (2 - lam) * dg - lam ^ 2 * (aRef : ℂ) * dg ^ 2 - α₄ - lam ^ 2 * (a - aRef) * u.g ^ 2 := by
  have hd : 3 - 4 * scalingDimension ε = ε := by unfold scalingDimension; ring
  have hc : (((L : ℝ) ^ ε : ℝ) : ℂ) - 1 = (((L : ℝ) ^ ε : ℝ) : ℂ) ^ 2 * (aRef : ℂ) * (gbar : ℂ) := by
    exact_mod_cast hfix
  have hd' : -(2 * scalingDimension ε) = -(3 - ε) / 2 := by unfold scalingDimension; ring
  dsimp only [concreteStep, nextCouplings, stepRCoef, id]
  rw [hd, hd']
  push_cast
  linear_combination (2 * u.g - (gbar : ℂ)) * hc

/-- The mass correction to the scaled linear term of B12. -/
theorem concreteStep_mass_correction (u : StepInput σ hσ) (v : WeightedKernels) :
    let lam : ℂ := ((L : ℝ) ^ ε : ℝ)
    let scale : ℂ := ((L : ℝ) ^ ((3 + ε) / 2) : ℝ)
    let aR := stepRCoef L ε D.cov M.P u
    let b := 48 * (∫ y, covariancePower L (scalingDimension ε) D.cov 3 y : ℝ)
    let α₄ : ℂ := lam * ∑ X ∈ Flow.sm L Flow.FSp.Δ₀, aR X 0
    let α₂ : ℂ := scale * ∑ X ∈ Flow.sm L Flow.FSp.Δ₀, aR X 1
    (concreteStep L hL (scalingDimension ε) D.cov M.P id v u).m - scale * u.m =
      -lam ^ 2 * b * u.g ^ 2 - α₂ - 6 * (D.cov.Cp 0 : ℂ) * α₄ := by
  have hg : 3 - 4 * scalingDimension ε = ε := by unfold scalingDimension; ring
  have hm : 3 - 2 * scalingDimension ε = (3 + ε) / 2 := by unfold scalingDimension; ring
  have hd : -(2 * scalingDimension ε) = -(3 - ε) / 2 := by unfold scalingDimension; ring
  dsimp only [concreteStep, nextCouplings, stepRCoef, id]
  rw [hg, hm, hd]
  push_cast
  ring

/-- The kernel component sends its unit box into a quarter of that box. -/
theorem kernel_quarter_box {L ε Kv cw : ℝ} (hL : 4096 ≤ L) (hε : 0 ≤ ε)
    (v w : kernelSpace) (hv : ‖v‖ ≤ Kv) (hw : ‖w‖ ≤ cw) (hKv : Kv ≤ cw / 8) :
    ‖v + kernelDilation (by linarith : 1 ≤ L) (scalingDimension ε) w‖ ≤ cw / 4 := by
  have hlarge : L ^ (-(1 / 4) : ℝ) ≤ 1 / 8 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4096) hL (by norm_num)).trans_eq ?_
    rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℝ) by norm_num [Real.rpow_natCast], ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have h := kernelDilation_bound (by linarith : 1 ≤ L) hε w
  calc
    _ ≤ ‖v‖ + ‖kernelDilation (by linarith : 1 ≤ L) (scalingDimension ε) w‖ := norm_add_le _ _
    _ ≤ Kv + L ^ (-(1 / 4) : ℝ) * ‖w‖ := add_le_add hv h
    _ ≤ cw / 8 + (1 / 8 : ℝ) * cw := add_le_add hKv
      (mul_le_mul hlarge hw (norm_nonneg _) (by norm_num))
    _ = _ := by ring


/-- The bare input with no polymer or kernel remainder lies in the analytic box. -/
theorem inStepRange_bare (hA : 0 ≤ A) (hRmax : 0 ≤ Rmax) {g m : ℂ}
    (hgm : InCouplingRange A gbar δ g m) :
    InStepRange (σ := σ) (hσ := hσ) L A Rmax κ c ε gbar δ η ⟨g, m, 0, fun _ _ => 0⟩ := by
  refine ⟨hgm, ?_, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩,
    (fun _ _ _ => rfl), ?_, ?_, ?_⟩
  · have hz (p : Fin 3) : (0 : WeightedKernels).data p = 0 := rfl
    unfold WeightedKernels.kernelNorm
    exact ciSup_le (fun p => by simpa only [hz, norm_zero] using hA)
  · intro X _
    refine ⟨⟨fun _ => 0, contDiff_const, ?_, ?_⟩, rfl⟩
    · intro j _ φ
      simp [iteratedFDeriv_fun_zero, sharp]
    · intro j _ φ
      simpa [iteratedFDeriv_fun_zero, sharp] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : Field σ hσ X => (0 : ℝ≥0∞)) (nhds φ) (nhds 0))
  · rw [(zeroPolymerNorms L 0 0 (activityRadius c gbar) κ).1]
    exact zero_le
  · rw [(zeroPolymerNorms L 0 0 (referenceRadius L ε) κ).2]
    exact zero_le

/-- The covariance coefficients of B12 can be bounded using the bare input. -/
theorem StepEstimates.covarianceCoefficient_bounds
    (H : StepEstimates K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius σ L hσ hL
      ε gbar p η D M) (hA : 0 ≤ A) (hg : 0 < gbar) :
    |36 * ∫ y, covariancePower L (scalingDimension ε) D.cov 2 y| ≤ K₀ * Real.log L ∧
    |48 * ∫ y, covariancePower L (scalingDimension ε) D.cov 3 y| ≤ K₀ * (L : ℝ) ^ (3 / 2 : ℝ) := by
  have hgm : InCouplingRange A gbar 0 (gbar : ℂ) 0 := by
    constructor
    · simpa only [sub_self, norm_zero] using (by positivity : 0 ≤ gbar / 2)
    · simpa only [norm_zero, sub_zero] using (mul_nonneg hA (Real.rpow_nonneg hg.le 2))
  have hb := inStepRange_bare (hσ := hσ) (L := L) (κ := κ) (c := c) (ε := ε) (η := η) hA hA hgm
  have h := H.stepCoefficients 0 ⟨(gbar : ℂ), 0, 0, fun _ _ => 0⟩ le_rfl (by norm_num) hb
  exact ⟨h.2.1, h.2.2.1⟩

end ConformalPhi4.BMS
