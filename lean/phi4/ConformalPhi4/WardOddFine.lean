import ConformalPhi4.WardLinearStability
import ConformalPhi4.WardOddMixed
import ConformalPhi4.WardProjectionSmall
import ConformalPhi4.WardJointFactor

/-! The two odd rows of Lemma 3.3 before dilation. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
variable {g m : ℂ} (ha : 0 ≤ fluctuationStrength L e κ')
  (hc : InCouplingRange A gbar (1/6) g m)
  (hv : ‖densityZero g m (ctAt L e D.cov)‖ ≤ Real.log 2)
  {z : E3} (x : X) (hz' : z ∈ cube x.val.pos) (full : Bool)
  (hm : Centered full L x.val) (hc₀ : 0 < c) (he₀ : 0 ≤ e)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hw : ∀ X φ, w X (-φ) = -w X φ)

def oddCharge (c G : ℝ) : ℝ≥0∞ := 1 + (1+ENNReal.ofReal (2+G/c)) * 2^8 * slopePrice
lemma oddCharge_fin (c G : ℝ) : oddCharge c G ≠ ⊤ := by unfold oddCharge slopePrice; finiteness

lemma odd_num {b r : ℝ≥0∞} (h8 : X.card ≤ 8) (hr : r ≤ 1 + ENNReal.ofReal (2+G/c)) :
    b + r * 2^X.card * (slopePrice*b) ≤ oddCharge c G * b := by
  rw [oddCharge,add_mul,one_mul,mul_assoc _ slopePrice b]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul hr (pow_le_pow_right₀ (by norm_num) h8) zero_le zero_le) zero_le)

include H hk hh hg ho hx h8 ha hc hv hc₀ hf ht in
theorem odd_fine (B : TraceBound σ hσ X) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := meanMark M.P (w X)
    let V := tilde (X := X) (hσ := hσ) L e D.cov g m
    let T := approx x hz' B full
    let a := 2^X.card * fieldNorm h κ (w X)
    let b := 2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X)
    Regular f ∧ Regular V ∧ Regular (oddRest T f V) ∧
      LinearBudget h (oddPoly T f V) (slopePrice * a) ∧
      LinearBudget t (oddPoly T f V) (slopePrice * b) ∧
      (∀ φ, fieldJet h (oddRest T f V) φ ≤
        oddCharge c G * a * ENNReal.ofReal (largeReg (2*κ) φ)) ∧
      zeroFieldNorm t (oddRest T f V) ≤ oddCharge c G * b := by
  intro h t f V T a b
  have h₁ : fieldNorm h κ (w X) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl hx _)
  have h₂ : zeroFieldNorm t (w X) ≠ ⊤ :=
    ne_top_of_le_ne_top ht (le_polymerNorm ho.pos le_rfl hx _)
  obtain ⟨hr,hj⟩ := H.mean_jet hk ha hh hx.2 (w X) h₁
  have hs : zeroFieldNorm h f ≤ a :=
    (hj 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  have hz₀ : zeroFieldNorm t f ≤ b := by
    refine (H.taylorFluctuation 0 X hx (w X)
      (ENNReal.add_ne_top.mpr ⟨h₂,ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁⟩)).2.2.2.trans_eq ?_
    rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ 2^X.card),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,mul_comm (ENNReal.ofReal K₀),mul_assoc]
    rfl
  have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hinv : ‖Complex.exp (V 0)‖ ≤ 2^8 := (inverse_weight g m _ hv).trans (pow_le_pow_right₀ one_le_two h8)
  have hV : Regular V := (H.traceBound hk hx.2 ha).potential_regular MeasurableSet.univ _ _ _
  have hT (φ) : directionNorm σ hσ X (T φ) ≤ 46 * directionNorm σ hσ X φ :=
    approx_le φ x hz' B full ho hx h8
  have hL := odd_cost hs hT hinv
  have hL' := odd_cost hz₀ hT hinv
  have hb : slopePrice * a ≠ ⊤ := ENNReal.mul_ne_top
    (by unfold slopePrice; finiteness) (ENNReal.mul_ne_top (by finiteness) h₁)
  have hR := hL.regular hh hb
  have hR' := hR.mul hV.neg.exp
  have hS := stable_tilde H hx hc
  refine ⟨hr,hV,hr.sub hR',hL,hL',?_,?_⟩
  · intro φ
    have hG : 0 ≤ G := by
      have hv' : (1/2:ℝ≥0∞) ≤ volume (blockRegion X \ ∅) := by
        simpa [scaledRegion] using scaled_volume_ge (L := 4) (by decide) hx.1.1 (W := ∅) (by simp)
      have hu := H.pointwiseField _ _ hx h8 ∅ MeasurableSet.empty (Set.empty_subset _) hv' 0 0 (by decide)
      have he' : 0 < Real.exp (1/8 * gbar * quarticOn (blockRegion X \ ∅)
          (0 : Field σ hσ X)) := Real.exp_pos _
      simp only [pow_zero,Nat.cast_zero,neg_zero,zero_div,Real.rpow_zero,mul_one,zero_reg] at hu
      by_contra! hn; exact (mul_neg_of_neg_of_pos hn he').not_ge (zero_le_one.trans hu)
    have h₃ := linear_stable H hk hh hg hx h8 hb hL hc₀ hG hV hS φ
    have hm : largeReg κ φ ≤ largeReg (2*κ) φ :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
    refine (Joint.jet_sub hr hR' h φ).trans ((add_le_add (hj φ)
      (h₃.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hm) zero_le))).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (odd_num h8 le_add_self) zero_le
  · have hV' : fieldJet t (fun ψ => Complex.exp (-V ψ)) 0 ≤ 2^X.card :=
      (hS 0).2.trans (pow_le_pow_right₀ (by norm_num) (card_filter_le _ _))
    refine (Joint.jet_sub hr hR' t 0).trans ((add_le_add hz₀
      ((fieldJet_mul_le hR hV.neg.exp ht₀ 0).trans (mul_le_mul hL'.zero hV' zero_le zero_le))).trans ?_)
    rw [mul_comm (slopePrice * b)]
    simpa only [one_mul] using (odd_num (c := c) (G := G) (r := 1) (b := b) h8 le_self_add)

include hw in
lemma mean_odd (M : FluctuationLaw D) (X) (v) :
    meanMark M.P (w X) (-v) = -meanMark M.P (w X) v := by
  rw [meanMark,meanMark,M.integral_flip,← integral_neg]
  simp only [map_neg,← neg_add,hw]

end
end ConformalPhi4.BMS.Projection
