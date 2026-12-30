import ConformalPhi4.WardEvenJet
import ConformalPhi4.WardProjectionFine
import ConformalPhi4.WardJointFactor

/-! Absorb degree n in a single application of B2(ii), before
paying for the exponential by B3. -/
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
variable {n : ℕ} {f Q V : Field σ hσ X → ℂ} {a b W : ℝ≥0∞}

def growth (c G : ℝ) (n : ℕ) := 2^n * (1+|G|/c^n)

lemma growth_pos (hc : 0 < c) (G : ℝ) (n : ℕ) : 0 < growth c G n := by
  unfold growth; positivity

lemma growth_bound (hg : 0 < gbar) (hc : 0 < c) {x A : ℝ} (ha : 1 ≤ A)
    (hx : 0 ≤ x) (hn : x^n ≤ G*gbar^(-(n:ℝ)/4)*A) :
    (x/activityRadius c gbar + 1)^n ≤ growth c G n * A := by
  let h := activityRadius c gbar
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hg _)
  have hr : 0 ≤ x/h := div_nonneg hx hh.le
  have hA := zero_lt_one.trans_le ha
  have he : h^n = c^n * gbar^(-(n:ℝ)/4) := by
    unfold h activityRadius
    rw [mul_pow,← Real.rpow_mul_natCast hg.le]
    congr 2; ring
  have h₀ : (x/h)^n ≤ |G|/c^n*A := by
    rw [div_pow,div_le_iff₀ (pow_pos hh _),he]
    refine hn.trans ?_
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self G)
      (Real.rpow_nonneg hg.le (-(n:ℝ)/4))) hA.le
    exact ht.trans_eq (by field_simp)
  unfold growth
  rw [mul_assoc,add_mul,one_mul]
  rcases le_total (x/h) 1 with hl|hl
  · refine (pow_le_pow_left₀ (add_nonneg hr zero_le_one) (show x/h+1 ≤ 2 by linarith) n).trans ?_
    exact le_mul_of_one_le_right (by positivity) (ha.trans (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (add_nonneg hr zero_le_one) (show x/h+1 ≤ 2*(x/h) by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (h₀.trans (le_add_of_nonneg_left hA.le)) (by positivity)

include H hk hg hx h8 in
theorem power_stable_reg (hc : 0 < c) (hn : n ≤ 9)
    (hQ : Regular Q) (hr : Regular V)
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (hb : Budget (activityRadius c gbar) n Q b) (φ : Field σ hσ X) :
    fieldJet (activityRadius c gbar) (fun ψ => Q ψ * Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (growth c G n) * 2^X.card * b * ENNReal.ofReal (largeReg κ φ) := by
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
  have h₁ := (hb φ).trans (mul_le_mul_of_nonneg_right hs zero_le)
  refine (fieldJet_mul_le hQ hr.neg.exp hh.le φ).trans
    ((mul_le_mul h₁ (stableJet hV φ) zero_le zero_le).trans ?_)
  rw [mul_right_comm,mul_right_comm _ b]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  unfold a
  rw [← mul_assoc (growth c G n)]
  exact absorption (growth_pos hc _ _).le hg hq _ φ

include H hk hg hx h8 in
theorem power_stable (hc : 0 < c) (hn : n ≤ 9)
    (hQ : Regular Q) (hr : Regular V)
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (hb : Budget (activityRadius c gbar) n Q b) (φ : Field σ hσ X) :
    fieldJet (activityRadius c gbar) (fun ψ => Q ψ * Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (growth c G n) * 2^X.card * b * ENNReal.ofReal (largeReg (2*κ) φ) := by
  have hm : largeReg κ φ ≤ largeReg (2*κ) φ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
  exact (power_stable_reg H hk hg hx h8 hc hn hQ hr hV hb φ).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hm) zero_le)

def price (c G : ℝ) (n : ℕ) (W : ℝ≥0∞) :=
  1 + (1 + ENNReal.ofReal (growth c G n)) * 2^8 * W

lemma price_le {r : ℝ≥0∞} (h8 : X.card ≤ 8)
    (hr : r ≤ 1 + ENNReal.ofReal (growth c G n)) :
    a + r * 2^X.card * (W*a) ≤ price c G n W * a := by
  rw [price,add_mul,one_mul,mul_assoc _ W a]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul hr (pow_le_pow_right₀ (by norm_num) h8) zero_le zero_le) zero_le)

include H hk hg hx h8 in
theorem peel_bound (hc : 0 < c) (hn : n ≤ 9)
    (hf : Regular f) (hQ : Regular Q) (hr : Regular V)
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (hj : ∀ φ, fieldJet (activityRadius c gbar) f φ ≤ a * ENNReal.ofReal (largeReg (2*κ) φ))
    (ht : zeroFieldNorm (referenceRadius L e) f ≤ b)
    (hb : Budget (activityRadius c gbar) n Q (W*a))
    (hs : Budget (referenceRadius L e) n Q (W*b)) :
    (∀ φ, fieldJet (activityRadius c gbar) (peel f Q V) φ ≤
      price c G n W * a * ENNReal.ofReal (largeReg (2*κ) φ)) ∧
    zeroFieldNorm (referenceRadius L e) (peel f Q V) ≤ price c G n W * b := by
  have hR := hQ.mul hr.neg.exp
  constructor
  · intro φ
    have h₁ := power_stable H hk hg hx h8 hc hn hQ hr hV hb φ
    refine (Joint.jet_sub hf hR _ φ).trans ((add_le_add (hj φ) h₁).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (price_le h8 le_add_self) zero_le
  · have hV' : fieldJet (referenceRadius L e) (fun ψ => Complex.exp (-V ψ)) 0 ≤ 2^X.card :=
      (hV 0).2.trans (pow_le_pow_right₀ (by norm_num) (card_filter_le _ _))
    have hu : 0 ≤ referenceRadius L e := Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine (Joint.jet_sub hf hR _ 0).trans ((add_le_add ht
      ((fieldJet_mul_le hQ hr.neg.exp hu 0).trans (mul_le_mul hs.zero hV' zero_le zero_le))).trans ?_)
    rw [mul_comm (W*b)]
    simpa only [one_mul] using (price_le (c := c) (G := G) (r := 1) (n := n) (W := W)
      (a := b) h8 le_self_add)

end
end ConformalPhi4.BMS.Projection
