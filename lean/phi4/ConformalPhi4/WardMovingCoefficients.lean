import ConformalPhi4.WardRegionUnit

/-! A coefficient bound uniform in the fine anchor. It retains the
weight of the entire coarse cover, also when this cover straddles
a boundary. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 1400000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open FSp
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 1 ≤ activityRadius c gbar)
  (ho : Odd L) (hg : 0 < gbar)
  {g m : ℂ} (hc : InCouplingRange A gbar (1/6) g m)
  (hv : ‖densityZero g m (ctAt L e D.cov)‖ ≤ Real.log 2)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) {y : Blk} (hy : y.lev = 0)
local notation "fX" => fun (X : Finset Blk) => meanMark M.P (w X)
local notation "vX" => fun (X : Finset Blk) => tilde (X := X) (hσ := hσ) L e D.cov g m



def pick (odd : Bool) (f V : Field σ hσ X → ℂ) :=
  if odd then firstCoef f V else matchZero f V

def radius (odd : Bool) (h : ℝ) := if odd then h else 1

def linearPrice : ℝ≥0∞ := (2^8 + coefPrice 1)*2^8

lemma linearPrice_fin : linearPrice ≠ ⊤ := by unfold linearPrice coefPrice; finiteness

lemma pick_bound {f V : Field σ hσ X → ℂ} (h8 : X.card ≤ 8) (hh : 0 < h)
    (hinv : ‖Complex.exp (V 0)‖ ≤ 2^X.card)
    (odd : Bool) {b : ℝ≥0∞} (hf : zeroFieldNorm h f ≤ 2^X.card * b) :
    ENNReal.ofReal (radius odd h) * ENNReal.ofReal ‖pick odd f V‖ ≤ linearPrice * b := by
  have ht : (2:ℝ≥0∞)^X.card ≤ 2^8 := pow_le_pow_right₀ (by norm_num) h8
  have hz := mul_le_mul_of_nonneg_right ht (show 0 ≤ b from zero_le)
  rw [linearPrice,mul_assoc,add_mul]
  cases odd
  · simp only [radius,pick,Bool.false_eq_true,if_false,ENNReal.ofReal_one,one_mul]
    refine (value_match h hinv hf).trans ((show _ ≤ 2^8 * (2^8*b) from ?_).trans le_self_add)
    rw [mul_comm]
    exact mul_le_mul ht hz zero_le zero_le
  · have he := slope_bound hh.le hf (hinv.trans (pow_le_pow_right₀ one_le_two h8))
    rw [CoefBound,pow_one] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hz zero_le).trans (le_add_of_nonneg_left zero_le))

include H hk ha hh ho hv hf ht hx h8 in
theorem pick_both (odd : Bool) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := meanMark M.P (w X)
    let V := tilde (X := X) (hσ := hσ) L e D.cov g m
    ENNReal.ofReal (radius odd h) * ENNReal.ofReal ‖pick odd f V‖ ≤
      linearPrice * fieldNorm h κ (w X) ∧
    ENNReal.ofReal (radius odd t) * ENNReal.ofReal ‖pick odd f V‖ ≤
      linearPrice * (ENNReal.ofReal K₀ * starExpense h t κ w X) := by
  intro h t f V
  have hh' := zero_lt_one.trans_le hh
  have ht' : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ho.pos) _
  have h₁ : fieldNorm h κ (w X) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl hx _)
  have h₂ : zeroFieldNorm t (w X) ≠ ⊤ :=
    ne_top_of_le_ne_top ht (le_polymerNorm ho.pos le_rfl hx _)
  obtain ⟨hr,hj⟩ := H.mean_jet hk ha hh' hx.2 (w X) h₁
  have hs : zeroFieldNorm h f ≤ 2^X.card * fieldNorm h κ (w X) :=
    (hj 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  have hz : zeroFieldNorm t f ≤ 2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X) := by
    refine (H.taylorFluctuation 0 X hx (w X)
      (ENNReal.add_ne_top.mpr ⟨h₂,ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁⟩)).2.2.2.trans_eq ?_
    rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ 2^X.card),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,mul_comm (ENNReal.ofReal K₀),mul_assoc]
    rfl
  have hinv : ‖Complex.exp (V 0)‖ ≤ 2^X.card := inverse_weight g m _ hv
  exact ⟨pick_bound h8 hh' hinv odd hs,pick_bound h8 ht' hinv odd hz⟩

include ho hy in
theorem pick_sum (a : Finset Blk → ℂ) (r : ℝ) (b : Finset Blk → ℝ≥0∞)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 →
      ENNReal.ofReal r * ENNReal.ofReal ‖a X‖ ≤ linearPrice * b X) :
    ∑ X ∈ sm L y, polymerWeight L 0 (X.image (up (L := L))) *
      (ENNReal.ofReal r * ENNReal.ofReal ‖a X‖) ≤ linearPrice * polymerNorm L 0 0 b := by
  have hs (X) (hx : X ∈ sm L y) : IsPoly L 0 X ∧ y ∈ X := by
    obtain ⟨hh,_,h⟩ := (mem_sm_iff ho.pos).mp hx
    rw [hy] at hh; exact ⟨hh,h⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (root_sum b _ hs) zero_le)
  rw [mul_sum]
  refine sum_le_sum fun X hX => ?_
  have h₁ := ha X (hs X hX).1 ((mem_sm_iff ho.pos).mp hX).2.1
  have h₂ : polymerWeight L 0 (X.image (up (L := L))) ≤ polymerWeight L 0 X := by
    simp only [polymerWeight,zero_mul,Real.rpow_zero,one_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by exact_mod_cast ho.pos : 1 ≤ (L:ℝ))
      (Nat.mul_le_mul_left 5 card_image_le))
  rw [mul_left_comm linearPrice]
  exact mul_le_mul h₂ h₁ zero_le zero_le

include H hk ha hh ho hv hf ht hy in
theorem moving_cost (odd : Bool) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := fun X => pick odd ((fX) X) ((vX) X)
    let price (r : ℝ) := ∑ X ∈ sm L y, polymerWeight L 0 (X.image (up (L := L))) *
      (ENNReal.ofReal (radius odd r) * ENNReal.ofReal ‖f X‖)
    price h ≤ linearPrice * globalFieldNorm L 0 0 h κ (fun X => w X) ∧
    price t ≤ linearPrice * ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) *
        globalFieldNorm L 0 0 h κ (fun X => w X)) := by
  intro h t f price
  refine ⟨pick_sum ho hy f _ (fun X => fieldNorm h κ (w X))
    (fun X hx h8 => (pick_both H hk ha hh ho hv w hf ht hx h8 odd).1),?_⟩
  refine (pick_sum ho hy f _ (fun X => ENNReal.ofReal K₀ * starExpense h t κ w X)
    (fun X hx h8 => (pick_both H hk ha hh ho hv w hf ht hx h8 odd).2)).trans ?_
  rw [polymerNorm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (polymerNorm_add_le L 0 0 (fun X => zeroFieldNorm t (w X))
    (fun X => ENNReal.ofReal ((t/h)^9) * fieldNorm h κ (w X))).trans_eq (by
      rw [polymerNorm_mul]; rfl)

end
end ConformalPhi4.BMS.Projection
