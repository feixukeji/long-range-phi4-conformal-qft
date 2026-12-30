import ConformalPhi4.WardLinearJet

/-! Absorb a linear polynomial in the quartic potential on a small set. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)

lemma factor_u {g : ℝ} (hg : 0 < g) (hc : 0 < c) (hG : 0 ≤ G)
    {A : ℝ} (ha : 1 ≤ A) (x : ℝ) (hx : x ≤ G*g^(-(1:ℝ)/4)*A) :
    let h := activityRadius c g
    let u := (1+G/c)*A*h
    0 < u ∧ x ≤ u ∧ u/h + 1 ≤ (2+G/c)*A := by
  intro h u
  have hv : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hg _)
  have hp := zero_lt_one.trans_le ha
  have h₁ : G*g^(-(1:ℝ)/4)*A = (G/c)*A*h := by
    unfold h activityRadius
    rw [neg_div]; field_simp
  refine ⟨by unfold u; positivity,hx.trans (h₁.trans_le ?_),?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp.le) hv.le
  · unfold u; rw [mul_div_cancel_right₀ _ hv.ne']; linarith

include H hk hh hg hx h8 in
theorem linear_stable {F : Field σ hσ X →L[ℝ] ℂ}
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hbF : LinearBudget (activityRadius c gbar) F b)
    (hc : 0 < c) (hG : 0 ≤ G) {V : Field σ hσ X → ℂ}
    (hr : Regular V)
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (φ : Field σ hσ X) :
    fieldJet (activityRadius c gbar) (fun ψ => F ψ * Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (2+G/c) * 2^X.card * b * ENNReal.ofReal (largeReg κ φ) := by
  let h := activityRadius c gbar
  let Q := quarticOn (blockRegion X) φ
  let a := Real.exp (1/8*gbar*Q) * largeReg κ φ
  have hq : 0 ≤ Q := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (Real.one_le_exp (mul_nonneg hk (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)))
  have hvol : (1/2:ℝ≥0∞) ≤ volume (blockRegion X \ ∅) := by
    simpa [scaledRegion] using scaled_volume_ge (L := 4) (by decide) hx.1.1 (W := ∅) (by simp)
  have hu := H.pointwiseField _ _ hx h8 ∅ MeasurableSet.empty (Set.empty_subset _)
    hvol φ 1 (by decide)
  simp only [pow_one,Nat.cast_one,Set.sdiff_empty] at hu
  rw [mul_assoc _ (Real.exp _) (largeReg _ _)] at hu
  obtain ⟨hp,hp',hl⟩ := factor_u hg hc hG ha _ hu
  have h₁ := (hbF.at_radius hh hp hp').trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal hl) zero_le)
  refine (fieldJet_mul_le (hbF.regular hh hb) hr.neg.exp hh.le φ).trans
    ((mul_le_mul h₁ (stableJet hV φ) zero_le zero_le).trans ?_)
  rw [mul_right_comm,mul_right_comm _ b]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  unfold a
  rw [← mul_assoc (2+G/c)]
  exact absorption (by positivity) hg hq _ φ

end
end ConformalPhi4.BMS.Projection
