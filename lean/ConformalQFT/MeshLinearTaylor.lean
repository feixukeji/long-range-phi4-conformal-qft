import ConformalQFT.MeshProjection
import ConformalPhi4.BMS.LinearTaylor

/-! Taylor bounds after the linear projection. The uncovered mesh sites
control the field amplitude, while the continuous gradient regulator
controls the rescaled field along the Taylor segment. -/

namespace ConformalQFT.Lattice.Mesh.Linear
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Linear
open scoped ENNReal
open private quartic_nonneg scaled_mesh from ConformalQFT.MeshPointwise
open private BMS.Order.scaled_reg from ConformalPhi4.BMS.TaylorField
open private BMS.Order.Linear.taylor from ConformalPhi4.BMS.LinearTaylor

set_option maxHeartbeats 1400000 in
theorem taylor_bound {n σ : ℕ} {hσ : 2 ≤ σ} (hn : 9 ≤ n) (hs : 4 ≤ σ)
    {κ cmin : ℝ} (hk : 0 < κ) (hc : 0 < cmin) :
    ∃ G > (0:ℝ), ∀ {M L : ℕ}, Odd M → ∀ ho : Odd L, 180 ≤ L → ∀ {ε d c : ℝ},
    ε ∈ Ioc (0:ℝ) (1/5) → d ∈ Ioc (0:ℝ) 1 → cmin ≤ c →
    ∀ {Z X : Finset Blk}, IsPoly L 1 Z → Z.card ≤ 8 → IsPoly L 0 X → X.card ≤ 8 →
    ∀ hu : ∀ x ∈ X, up (L := L) x ∈ Z,
    ∀ {f : BMS.Field σ hσ X → ℂ}, ContDiff ℝ n f → (∀ x, f (-x) = f x) → Projection.flat (bar X) f →
    ∀ {U : ℝ≥0∞}, U ≠ ⊤ → (∀ ψ, BMS.Order.fieldJet n (activityRadius c d) f ψ ≤
      U * ENNReal.ofReal (largeReg (2*κ) ψ)) → ∀ φ : BMS.Field σ hσ Z,
    BMS.Order.fieldJet n (activityRadius c d) (fun ψ => f (shrinkField ho (scalingDimension ε) hu ψ)) φ ≤
      ENNReal.ofReal (factor n (control cmin G) * Real.exp (1/8*d*quartic (M*L) (region M X) φ) *
        largeReg κ φ) * (ENNReal.ofReal (delta L (scalingDimension ε)) * U) := by
  obtain ⟨C, hC, hsob⟩ := cube_sobolev σ hs
  let B := PointwiseEstimates.coefficient C κ (1/8)
  have hB : 0 < B := by unfold B PointwiseEstimates.coefficient; positivity
  let G := B / Real.exp 1
  have hG : 0 < G := div_pos hB (Real.exp_pos _)
  have hctrl : control cmin G = B / cmin := by
    unfold BMS.Order.Linear.control G
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  refine ⟨G, hG, ?_⟩
  intro M L hM ho hl ε d c he hd hc' Z X hz hZ hx h8 hu f hf heven hflat U hU hj φ
  let h := activityRadius c d
  let s := (L:ℝ)^(-scalingDimension ε)
  let E := 1/8*d*quartic (M*L) (region M X) φ + κ*gradientEnergy φ
  have hd₀ := hd.1
  have hh : 0 < h := mul_pos (hc.trans_le hc') (Real.rpow_pos_of_pos hd₀ _)
  have hΔ : 7/10 ≤ scalingDimension ε := by unfold scalingDimension; linarith [he.2]
  have hs₀ : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast ho.pos) _
  have hs₁ : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) (by linarith)
  have hgrad := GaussianSquare.grad_nonneg φ
  have hQ := quartic_nonneg (M*L) (region M X) φ
  have hreg : κ*gradientEnergy φ ≤ E := le_add_of_nonneg_left (by positivity)
  have hE := (mul_nonneg hk.le hgrad).trans hreg
  have hdir : directionNorm σ hσ Z φ ≤ control cmin G * h * (1+E) := by
    have hv := remaining_half ho (by omega) hM (i := 0) hz.2 hz.1.1 hx.2 h8
    have hb : PointwiseEstimates.PositiveBound φ (1 + C * gradientEnergy φ) := by
      intro x a ha y hy
      have ht := hsob φ x a y hy
      rw [if_neg ha, zero_add] at ht
      exact (PointwiseEstimates.linearize _).trans (add_le_add_right ht _)
    have ht : d^(1/4:ℝ) * directionNorm σ hσ Z φ ≤ B * (1+E) :=
      (scaled_mesh ho.pos hz hZ (hM.mul ho) hv hd (by positivity) hb).trans
        (PointwiseEstimates.field_linear hC hk (by norm_num : (0:ℝ) < 1/8) hd₀ hgrad hQ)
    refine ((le_div_iff₀' (by positivity : 0 < d^(1/4:ℝ))).mpr ht).trans ?_
    unfold h activityRadius
    rw [hctrl, Real.rpow_neg hd₀.le]
    calc
      _ = B / cmin * (cmin * (d^(1/4:ℝ))⁻¹) * (1+E) := by field_simp
      _ ≤ _ := by gcongr
  let T : BMS.Field σ hσ Z →L[ℝ] BMS.Field σ hσ X :=
    ⟨_, continuous_shrinkField ho hu (scalingDimension ε)⟩
  have h₀ := (origin hn ho hl hx h8 hu hΔ hf heven hflat h).trans
    (mul_le_mul_of_nonneg_left ((hj 0).trans_eq
      (by rw [Projection.zero_reg, ENNReal.ofReal_one, mul_one])) zero_le)
  have hctrl₀ : 0 < control cmin G := by rw [hctrl]; exact div_pos hB hc
  rw [largeReg, mul_assoc (factor ..), ← Real.exp_add]
  refine BMS.Order.Linear.taylor (hf.comp T.contDiff) φ hh (div_pos hh hs₀) hctrl₀ hE
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU) hdir h₀ ?_
  intro t ht
  have hscale : (h/(h/s))^n ≤ delta L (scalingDimension ε) := by
    rw [show h/(h/s) = s by field_simp]
    exact (pow_le_pow_of_le_one hs₀.le hs₁ (by omega : 6 ≤ n)).trans (sixth ho hΔ)
  have hr := (Projection.scaled_reg hk.le ho (by omega) he.2 hz hx hu (t • φ)).trans
    ((regulatorOn_le_large hk.le _ _).trans (BMS.Order.scaled_reg φ hk hreg ht))
  have htop := (high ho hu hf hh (t • φ)).trans
    ((hj _).trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hr) zero_le))
  exact (mul_le_mul (ENNReal.ofReal_le_ofReal hscale) htop zero_le zero_le).trans_eq
    (by rw [← mul_assoc, mul_comm])

end ConformalQFT.Lattice.Mesh.Linear
