import ConformalPhi4.WardModeTriangular

/-! Uniform estimates for the coefficients, including the one-block
polymer weight and the full radius to the degree of each monomial. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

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
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hy : Δ₀ ∈ X)
local notation "fX" => fun (X : Finset Blk) => meanMark M.P (w X)
local notation "vX" => fun (X : Finset Blk) => tilde (X := X) (hσ := hσ) L e D.cov g m

def totalPrice (k : ℝ) := triangular k * rawPrice * 2^8

lemma totalPrice_fin (k : ℝ) : totalPrice k ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (triangular_fin k) rawPrice_fin) (by finiteness)

def scaledCost (j : Mode) (L : ℕ) (r : ℝ) (a : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L:ℝ)^5) * (ENNReal.ofReal (r^j.degree) * ENNReal.ofReal ‖a‖)

theorem total_bound (hl : 0 < L) {v k : ℝ} {f V : RemainderData σ hσ}
    {b : Finset Blk → ℝ≥0∞} (hr : 1 ≤ h) (hk : |v| ≤ k)
    (hb : ∀ X, IsPoly L 0 X → X.card ≤ 8 → Δ₀ ∈ X →
      Raw h (f X) (V X) (rawPrice * (2^X.card * b X))) (j : Mode) :
    scaledCost j L h (j.total L v f V) ≤ totalPrice k * polymerNorm L 0 0 b := by
  have hs (X) (hx : X ∈ sm L Δ₀) : IsPoly L 0 X ∧ Δ₀ ∈ X :=
    ⟨((mem_sm_iff hl).mp hx).1,((mem_sm_iff hl).mp hx).2.2⟩
  unfold scaledCost Mode.total
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (norm_sum_le _ _)) zero_le) zero_le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (root_sum b _ hs) zero_le)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun X hX => ?_
  obtain ⟨hx,h8,hy⟩ := (mem_sm_iff hl).mp hX
  have h₁ := (hb X hx h8 hy).convert hr hk j
  have h₂ : ENNReal.ofReal ((L:ℝ)^5) ≤ polymerWeight L 0 X := by
    simp only [polymerWeight,zero_mul,Real.rpow_zero,one_mul]
    have h₀ : (1:ℝ) ≤ L := by exact_mod_cast hl
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ h₀ (by have := card_pos.mpr hx.1.1; omega))
  refine (mul_le_mul h₂ h₁ zero_le zero_le).trans ?_
  have h₃ : (2:ℝ≥0∞)^X.card ≤ 2^8 := pow_le_pow_right₀ (by norm_num) h8
  unfold totalPrice
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ zero_le) zero_le) zero_le) zero_le)
    (le_of_eq (by ac_rfl))

include H hk ha hh ho hg hc hv hf ht hx h8 hy in
theorem raw_both :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := meanMark M.P (w X)
    let V := tilde (X := X) (hσ := hσ) L e D.cov g m
    Raw h f V (rawPrice * (2^X.card * fieldNorm h κ (w X))) ∧
    Raw t f V (rawPrice * (2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X))) := by
  intro h t f V
  let B := H.traceBound hk hx.2 ha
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
  have hV : Regular V := B.potential_regular MeasurableSet.univ _ _ _
  have hS := stable_tilde H hx hc
  refine ⟨raw_coefficients ho hx h8 hy B hh' hr hV hinv ?_ hs,
    raw_coefficients ho hx h8 hy B ht' hr hV hinv (Wick.star_stable hS 0) hz⟩
  have hq : 0 ≤ quarticOn (blockRegion X) (0 : Field σ hσ X) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  refine (stableJet hS 0).trans ((ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq)))).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

include H hk ha hh ho hg hc hv hf ht in
theorem coordinate_bounds (hstar : 1 ≤ referenceRadius L e)
    {k : ℝ} (hk' : |ctAt L e D.cov| ≤ k) (j : Mode) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := j.total L (ctAt L e D.cov) (fX) (vX)
    let N := globalFieldNorm L 0 0 h κ (fun X => w X)
    scaledCost j L h a ≤ totalPrice k * N ∧
    scaledCost j L t a ≤ totalPrice k * ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) * N) := by
  intro h t a N
  have h₁ (X) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hy : Δ₀ ∈ X) :=
    raw_both H hk ha hh ho hg hc hv w hf ht hx h8 hy
  refine ⟨total_bound (b := fun X => fieldNorm h κ (w X)) (f := fX) (V := vX) ho.pos hh hk' (fun X hx h8 hy => (h₁ X hx h8 hy).1) j,?_⟩
  refine (total_bound (b := fun X => ENNReal.ofReal K₀ * starExpense h t κ w X)
    (f := fX) (V := vX) ho.pos hstar hk' (fun X hx h8 hy => (h₁ X hx h8 hy).2) j).trans ?_
  rw [polymerNorm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (polymerNorm_add_le L 0 0 (fun X => zeroFieldNorm t (w X))
    (fun X => ENNReal.ofReal ((t/h)^9) * fieldNorm h κ (w X))).trans_eq (by
      rw [polymerNorm_mul]; rfl)

end
end ConformalPhi4.BMS.Projection
