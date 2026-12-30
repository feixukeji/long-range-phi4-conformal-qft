import ConformalPhi4.WardMovingLinear

/-! The product of a changed potential and a point evaluation
needs just one regulator. Square the estimate and use the unchanged
quartic decay on one factor. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 1550000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
variable {n : ℕ} {f Q V : Field σ hσ X → ℂ} {a b W : ℝ≥0∞}



include H hk hg hx h8 in
lemma size_absorb (hc : 0 < c) (hn : n ≤ 9)
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (φ : Field σ hσ X) :
    size (activityRadius c gbar) φ ^ n *
      fieldJet (activityRadius c gbar) (fun ψ => Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (growth c G n) * 2^8 * ENNReal.ofReal (largeReg κ φ) := by
  let h := activityRadius c gbar
  let T := quarticOn (blockRegion X) φ
  let a := Real.exp (1/8*gbar*T) * largeReg κ φ
  have hq : 0 ≤ T := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (Real.one_le_exp (mul_nonneg hk (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)))
  have hvol : (1/2:ℝ≥0∞) ≤ volume (blockRegion X \ ∅) := by
    simpa [scaledRegion] using scaled_volume_ge (L := 4) (by decide) hx.1.1 (W := ∅) (by simp)
  have hu := H.pointwiseField _ _ hx h8 ∅ MeasurableSet.empty (Set.empty_subset _)
    hvol φ n hn
  rw [Set.sdiff_empty,mul_assoc _ (Real.exp _) (largeReg _ _)] at hu
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hg _)
  have hd := apply_nonneg (directionNorm σ hσ X) φ
  have hs : size h φ ^ n ≤ ENNReal.ofReal (growth c G n * a) := by
    rw [size,← ENNReal.ofReal_pow (add_nonneg (div_nonneg hd hh.le) zero_le_one)]
    exact ENNReal.ofReal_le_ofReal (growth_bound hg hc ha hd hu)
  refine (mul_le_mul hs (stableJet hV φ) zero_le zero_le).trans ?_
  unfold a
  rw [← mul_assoc (growth c G n)]
  exact (absorption (growth_pos hc _ _).le hg hq _ φ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) h8) zero_le) zero_le)

lemma interpolated {x y g a b : ℝ≥0∞} (h₁ : x^2 * y ≤ g*b)
    (h₂ : y ≤ a*b) {u : ℝ} (hu : g*a ≤ ENNReal.ofReal u) :
    x*y ≤ ENNReal.ofReal (Real.sqrt u)*b := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  have he : ENNReal.ofReal u ≤ ENNReal.ofReal (Real.sqrt u ^ 2) := by
    rw [Real.sq_sqrt']; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc
    _ = (x^2*y) * y := by ring
    _ ≤ (g*b)*(a*b) := mul_le_mul h₁ h₂ zero_le zero_le
    _ = g*a*b^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu.trans he) zero_le

def pointGap (c G a : ℝ) := Real.sqrt ((2*growth c G 2*2^8)*a)

include H hk hg hx h8 in
theorem point_gap (hc : 0 < c) {V' : Field σ hσ X → ℂ}
    (ha₀ : 0 ≤ fluctuationStrength L e κ') (hr : Regular V) (hr' : Regular V')
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (hV' : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V')
    {a : ℝ} (hf : fieldNorm (activityRadius c gbar) κ
      (fun ψ => Complex.exp (-V ψ) - Complex.exp (-V' ψ)) ≤ ENNReal.ofReal a)
    {z : E3} (x : X) (hz : z ∈ cube x.val.pos) :
    let h := activityRadius c gbar
    fieldNorm h κ (fun ψ => (Wick.evaluate x z ψ:ℂ) *
      (Complex.exp (-V ψ) - Complex.exp (-V' ψ))) ≤ ENNReal.ofReal (pointGap c G a * h) := by
  intro h
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hg _)
  let g := fun ψ => Complex.exp (-V ψ) - Complex.exp (-V' ψ)
  have h₀ : Regular g := hr.neg.exp.sub hr'.neg.exp
  apply fieldNorm_le_of_jet
  intro φ
  let R := ENNReal.ofReal (largeReg κ φ)
  let w := ENNReal.ofReal (growth c G 2)*2^8
  have ha : size h φ ^ 2 * fieldJet h g φ ≤ (w+w)*R := by
    have he := Joint.jet_sub hr.neg.exp hr'.neg.exp h φ
    refine (mul_le_mul_of_nonneg_left he zero_le).trans ?_
    rw [mul_add,add_mul]
    exact add_le_add (size_absorb H hk hg hx h8 hc (by decide) hV φ)
      (size_absorb H hk hg hx h8 hc (by decide) hV' φ)
  have hb := (fieldJet_le_fieldNorm_mul h κ g φ).trans (mul_le_mul_of_nonneg_right hf zero_le)
  have hw : (w+w)*ENNReal.ofReal a ≤ ENNReal.ofReal ((2*growth c G 2*2^8)*a) := by
    have hG := growth_pos hc G 2
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    unfold w; exact le_of_eq (by ring)
  have hq := interpolated ha hb hw
  have ht := read_bound x hz (H.traceBound hk hx.2 ha₀) hh φ (zeroIndex 2)
  refine (fieldJet_mul_le ht.1 h₀ hh.le φ).trans
    ((mul_le_mul_of_nonneg_right ht.2 zero_le).trans ?_)
  rw [mul_right_comm,pointGap,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [mul_right_comm _ (ENNReal.ofReal h) (ENNReal.ofReal (largeReg κ φ))]
  exact mul_le_mul_of_nonneg_right hq zero_le

end
end ConformalPhi4.BMS.Projection
