import ConformalPhi4.WardEvenStability

/-! The second row of Lemma 3.3 before dilation. -/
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
  {z : E3} (x : X) (hz' : z ∈ cube x.val.pos)
  (hm : Centered true L x.val) (hc₀ : 0 < c) (he₀ : 0 ≤ e)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hw : ∀ X φ, w X (-φ) = w X φ)

def evenCharge (c G : ℝ) : ℝ≥0∞ :=
  price c G 4 (coefPrice 4) * (price c G 2 quadPrice * matchCost)

lemma evenCharge_fin (c G : ℝ) : evenCharge c G ≠ ⊤ := by
  unfold evenCharge price quadPrice coefPrice matchCost
  finiteness

lemma evenCharge_one (c G : ℝ) : 1 ≤ evenCharge c G := by
  unfold evenCharge price matchCost
  exact one_le_mul_of_one_le_of_one_le le_self_add
    (one_le_mul_of_one_le_of_one_le le_self_add le_self_add)

include H hk hh hg ho hx h8 ha hc hv hc₀ hf ht in
theorem even_fine (B : TraceBound σ hσ X) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := meanMark M.P (w X)
    let V := tilde (X := X) (hσ := hσ) L e D.cov g m
    let a := 2^X.card * fieldNorm h κ (w X)
    let b := 2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X)
    Regular (evenRest x hz' f V) ∧ flat z (evenRest x hz' f V) ∧
    (∀ φ, fieldJet h (evenRest x hz' f V) φ ≤
      evenCharge c G * a * ENNReal.ofReal (largeReg (2*κ) φ)) ∧
    zeroFieldNorm t (evenRest x hz' f V) ≤ evenCharge c G * b := by
  intro h t f V a b
  obtain ⟨hr,hV,_,_,hR⟩ := fine_estimates H hk hh hg ho hx ha hc hv w hf ht
  obtain ⟨h₁,h₂⟩ := hR h8
  have hS := stable_tilde H hx hc
  have hi : ‖Complex.exp (V 0)‖ ≤ 2^8 :=
    (inverse_weight g m _ hv).trans (pow_le_pow_right₀ one_le_two h8)
  have ht' : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast ho.pos) _
  have h₀ : zeroFieldNorm h (residual f V) ≤ matchCost * a :=
    (h₁ 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  have hq := quadratic_budget x hz' B ho hx h8 hh h₀ hi
  have hq' := quadratic_budget x hz' B ho hx h8 ht' h₂ hi
  obtain ⟨h₃,h₄⟩ := peel_bound H hk hg hx h8 hc₀ (by decide : 2 ≤ 9)
    (residual_regular hr hV) (quadratic_regular x hz' B) hV hS h₁ h₂ hq hq'
  have h₅ : zeroFieldNorm h (afterTwo x hz' f V) ≤ price c G 2 quadPrice * (matchCost*a) :=
    (h₃ 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  have hq₄ := quartic_budget x hz' B hh h₅ hi
  have hq₄' := quartic_budget x hz' B ht' h₄ hi
  obtain ⟨htwo,hend⟩ := stages_regular x hz' B hr hV
  refine ⟨hend,evenRest_flat x hz' B hr hV,?_⟩
  have hrest := peel_bound H hk hg hx h8 hc₀ (by decide : 4 ≤ 9)
    htwo (quartic_regular x hz' B) hV hS h₃ h₄ hq₄ hq₄'
  unfold evenCharge
  rw [mul_assoc _ _ b,mul_assoc _ matchCost b]
  refine ⟨fun φ => ?_,hrest.2⟩
  rw [mul_assoc _ _ a,mul_assoc _ matchCost a]
  exact hrest.1 φ

include hw in
lemma mean_even (M : FluctuationLaw D) (X) (v) :
    meanMark M.P (w X) (-v) = meanMark M.P (w X) v := by
  rw [meanMark,meanMark,M.integral_flip]
  simp only [map_neg,← neg_add,hw]

end
end ConformalPhi4.BMS.Projection
