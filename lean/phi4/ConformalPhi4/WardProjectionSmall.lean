import ConformalPhi4.WardProjectionFine

/-! Small inputs, after subtracting the full coarse tilde weight. -/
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

include H hz hsmall in
lemma nonneg_G : 0 ≤ G := by
  have hs : (1/2:ℝ≥0∞) ≤ volume (blockRegion Z \ ∅) := by
    simpa [scaledRegion] using scaled_volume_ge (L := 4) (by decide) hz.1.1
      (W := ∅) (by simp)
  have h := H.pointwiseField _ _ hz hsmall ∅ MeasurableSet.empty (Set.empty_subset _)
    hs 0 0 (by decide)
  have hu : 0 < Real.exp (1/8 * gbar * quarticOn (blockRegion Z \ ∅)
      (0 : Field σ hσ Z)) := Real.exp_pos _
  simp only [pow_zero,Nat.cast_zero,neg_zero,zero_div,Real.rpow_zero,mul_one,zero_reg] at h
  by_contra! hn
  exact (mul_neg_of_neg_of_pos hn hu).not_ge (zero_le_one.trans h)

include H hk hh hg hd ho hl he hz hsmall hx h8 hu ha hc hv hf ht hn in
theorem piece_bounds :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := ENNReal.ofReal (((L:ℝ)^(-scalingDimension e))^n)
    let F := piece ho e D.cov M.P g m w Z X
    Regular F ∧
    fieldNorm h κ F ≤ ENNReal.ofReal G * 2^Z.card *
      (2 * a * (matchCost * (2^X.card * fieldNorm h κ (w X)))) ∧
    zeroFieldNorm t F ≤ a * (matchCost * (2^X.card * (ENNReal.ofReal K₀ * starExpense h t κ w X))) *
      2^Z.card := by
  intro h t a F
  obtain ⟨hf₀,hv₀,_,_,hjet⟩ := fine_estimates H hk hh hg ho hx ha hc hv w hf ht
  have hj := residual_regular hf₀ hv₀
  have hn' := residual_order w hn M g m X hf₀ hv₀
  have hn₉ : n ≤ 9 := by rcases hn with h|⟨h,_⟩ <;> omega
  have hm := (region_meas Z).diff (scaled_meas ho.pos X)
  have hV := (H.stability _ _ hz.2 _ hm Set.sdiff_subset _ _ hc).2.2
  obtain ⟨hu₀,hu₁⟩ := H.uncovered_bounds hk ha ho hg hc hz X
  have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : matchCost * (2^X.card * fieldNorm h κ (w X)) ≠ ⊤ :=
    ENNReal.mul_ne_top finite_matchCost (ENNReal.mul_ne_top (by finiteness)
      (ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl hx _)))
  unfold F
  rw [piece_small ho hz hu h8]
  refine ⟨(hj.shrink ho hu _ hd).mul hu₀,?_,?_⟩
  · exact taylor_field H hk hh hg hd ho hl he hz hsmall hx h8 hu hj hn₉ hn' hp
      (hjet h8).1 (nonneg_G H hz hsmall) hu₀ hV
  · exact (fieldJet_mul_le (hj.shrink ho hu _ hd) hu₀ ht₀ 0).trans
      (mul_le_mul ((shrink_low ho hu hj ht₀ hd hn').trans
        (mul_le_mul_of_nonneg_left (hjet h8).2 zero_le)) (hu₁ 0).2 zero_le zero_le)

end
end ConformalPhi4.BMS.Projection
