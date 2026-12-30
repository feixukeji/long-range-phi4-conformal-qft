import ConformalPhi4.WardProjectionFactor
import ConformalPhi4.WardFieldParity

/-! First row of Lemma 3.3. Both norms use the identical value-matching
coefficient, with cost 4^|X| before shrinking. -/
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
variable {g m : ℂ} {y : Blk} {n : ℕ}
  (ha : 0 ≤ fluctuationStrength L e κ')
  (hc : InCouplingRange A gbar (1/6) g m)
  (hv : ‖densityZero g m (ctAt L e D.cov)‖ ≤ Real.log 2)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hn : n = 1 ∨ n = 2 ∧ ∀ X φ, w X (-φ) = w X φ)

include H hc hx in
lemma stable_tilde :
    StablePotential (X := X) (hσ := hσ) (activityRadius c gbar) (referenceRadius L e)
      gbar (blockRegion X) (tilde L e D.cov g m) := by
  have h := (H.stability X 0 hx.2 (blockRegion X) (region_meas _) (Set.Subset.refl _) g m hc).2.1
  rw [potential_full] at h
  have hu : ctAt L e D.cov = (L:ℝ)^(-(3-e)/2) * (D.Cp:E3 → ℝ) 0 := by
    rw [ctAt,scalingDimension,show -(2*((3-e)/4)) = -(3-e)/2 by ring]
  change StablePotential (hσ := hσ) (X := X) _ _ _ _ (potential Set.univ g m (ctAt L e D.cov))
  rw [hu]
  exact h

include H hk hh hg ho hx ha hc hv hf ht in
theorem fine_estimates :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := meanMark M.P (w X)
    let V := tilde (X := X) (hσ := hσ) L e D.cov g m
    let a := 2^X.card * fieldNorm h κ (w X)
    let b := 2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X)
    Regular f ∧ Regular V ∧
      ENNReal.ofReal ‖coefficient L e D.cov M.P g m (w X)‖ ≤ a * 2^X.card ∧
      ENNReal.ofReal ‖coefficient L e D.cov M.P g m (w X)‖ ≤ b * 2^X.card ∧
      (X.card ≤ 8 →
        (∀ φ, fieldJet h (residual f V) φ ≤ matchCost * a * ENNReal.ofReal (largeReg (2*κ) φ)) ∧
        zeroFieldNorm t (residual f V) ≤ matchCost * b) := by
  intro h t f V a b
  have h₁ : fieldNorm h κ (w X) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl hx _)
  have h₂ : zeroFieldNorm t (w X) ≠ ⊤ :=
    ne_top_of_le_ne_top ht (le_polymerNorm ho.pos le_rfl hx _)
  obtain ⟨hr,hj⟩ := H.mean_jet hk ha hh hx.2 (w X) h₁
  have hs : zeroFieldNorm h f ≤ a :=
    (hj 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  have hz' : zeroFieldNorm t f ≤ b := by
    refine (H.taylorFluctuation 0 X hx (w X)
      (ENNReal.add_ne_top.mpr ⟨h₂,ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁⟩)).2.2.2.trans_eq ?_
    rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ 2^X.card),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,mul_comm (ENNReal.ofReal K₀),mul_assoc]
    rfl
  have hinv : ‖Complex.exp (V 0)‖ ≤ 2^X.card := inverse_weight g m _ hv
  have hV : Regular V := (H.traceBound hk hx.2 ha).potential_regular MeasurableSet.univ _ _ _
  refine ⟨hr,hV,value_match h hinv hs,value_match t hinv hz',fun hX => ?_⟩
  have hv' := stable_tilde H hx hc
  constructor
  · intro φ
    have hq : 0 ≤ quarticOn (blockRegion X) φ := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have he₀ : 1 ≤ largeReg (2*κ) φ := Real.one_le_exp (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
    refine residual_jet hr hV hh.le hinv hX hs (ENNReal.one_le_ofReal.mpr he₀) (hj φ) ?_
    refine (stableJet hv' φ).trans ((ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq)))).trans_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  · have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h' := residual_jet hr hV ht₀ hinv hX hz' (φ := 0) (q := 1) le_rfl
      (by rw [mul_one]; exact hz') ((hv' 0).2.trans (pow_le_pow_right₀ (by norm_num)
        (card_filter_le _ _)))
    rw [mul_one] at h'
    exact h'

include hn in
theorem residual_order (M : FluctuationLaw D) (g m : ℂ) (X)
    (hf' : Regular (meanMark M.P (w X))) (hv' : Regular (tilde (X := X) (hσ := hσ) L e D.cov g m)) :
    Vanish (residual (meanMark M.P (w X)) (tilde L e D.cov g m)) n := by
  refine residual_vanish hf' hv' ?_ (fun _ => potential_neg MeasurableSet.univ _ _ _ _)
  · rcases hn with hn|⟨hn,he⟩
    · exact .inl hn
    refine .inr ⟨hn,fun x => ?_⟩
    have hmean : meanMark M.P (w X) (-x) = meanMark M.P (w X) x := by
      rw [meanMark,meanMark,M.integral_flip]
      simp only [map_neg,← neg_add,he]
    exact hmean

end
end ConformalPhi4.BMS.Projection
