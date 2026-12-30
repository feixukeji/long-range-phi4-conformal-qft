import ConformalPhi4.WardNoiseTerm

/-! Both norms of the integrated product. No enlargement of the
regulator in the measured output after dilation. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  (hc : InCouplingRange A gbar (1/6) u.g u.m)
  (J : ∀ X, Activity σ hσ X) (hj : SupportedOnPolymers L 0 (fun X => J X))
  (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (J X) ≠ ⊤)
  (ht : ∀ X, zeroFieldNorm (referenceRadius L e) (J X) ≠ ⊤)
  (τ : ℂ)
variable {K₃ C₃ G₃ γ₃ p₃ : ℝ}
  (H' : LocalEstimates K₁ K₃ Kv C₃ A (2*κ) (2*κ') c γ₃ G₃ σ L hσ e gbar p₃ D M)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  {k : ℝ} (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
  (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z) (hS : Ok (Tch L) S)

def weightSum (Z : Finset Blk) (S : Finset Label) (L : ℕ)
    (n : Finset Blk → ℝ≥0∞) (d : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^Z.card *
    (if Ok (Tch L) S then ∏ i ∈ S, weight (fun X => (n X).toReal) d.toReal i else 0))

lemma weightSum_eq (Z : Finset Blk) {n : Finset Blk → ℝ≥0∞} {d : ℝ≥0∞}
    (ho : Odd L) (hS : Ok (Tch L) S) (hn : ∀ X, n X ≠ ⊤) (hd : d ≠ ⊤) :
    weightSum Z S L n d = 2^Z.card * (2^(occ S).card * ∏ i ∈ S, charge n d i) := by
  rw [weightSum,if_pos hS,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,prod_weight ho.pos hS (fun _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hd,show (fun X => ENNReal.ofReal (n X).toReal) = n from
      funext fun X => ENNReal.ofReal_toReal (hn X)]

def hCost (h κ : ℝ) (J : ∀ X, Activity σ hσ X) (X : Finset Blk) := fieldNorm h κ (J X)

def tCost (h t κ K₀ : ℝ) (J : ∀ X, Activity σ hσ X) (X : Finset Blk) :=
  ENNReal.ofReal K₀ * starExpense h t κ J X

include H hk ha hh T hc hj hf ht H' hr hg hd hs hz he in
theorem weightedTerm_bound :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := weightedTerm ho e D.cov M.P u J r Z τ S
    let A := ENNReal.ofReal ‖τ‖
    Regular F ∧
    fieldNorm h k F ≤ ENNReal.ofReal b * weightSum Z S L (hCost h κ J)
      (A * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) ∧
    zeroFieldNorm t F ≤ ENNReal.ofReal b * weightSum Z S L (tCost h t κ K₀ J)
      (A * ENNReal.ofReal (CL*gbar)) := by
  intro h t F a
  by_cases hS : Ok (Tch L) S
  swap
  · have h₀ : F = fun _ => 0 := by
      funext φ; simp only [F,weightedTerm,dif_pos hz,wgt,if_neg hS]
    rw [h₀]
    exact ⟨Regular.const _,by simp [fieldNorm],by simp [zeroFieldNorm]⟩
  have hy : ∀ x ∈ occ S, x.lev = 0 :=
    fun x hx => kids_level ho (i := 0) hz.2 x (fine_subset ho hz he hx)
  have hu (x) (hx : x ∈ occ S) : up (L := L) x ∈ Z := he ▸ mem_supp_cl hx
  have hp := product_any H hk ha hh T hc J hf τ hg hS hy
  have hm := (weighted_regular H' hk ha hh hy hr hp).2
  have hjet := weighted_field H' hk ha hh hy hr hp
  have hz₀ (ζ : Field σ hσ (occ S)) := star_product H hk T hc J hj hf ht τ hS hy ζ
  have hb := weighted_zero H' hk ha hh hy hr hp (hz₀ 0).1 (t := t) (fun ζ => (hz₀ ζ).2)
  obtain ⟨hr',hj'⟩ := H.uncovered_bounds hk ha ho hg hc hz (occ S)
  have h₁ (X) : tCost h t κ K₀ J X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ht X,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf X)⟩)
  unfold F
  rw [weightedTerm_eq T J τ hz he hS,weightSum_eq _ ho hS (show ∀ X, hCost h κ J X ≠ ⊤ from hf)
    (by unfold a; finiteness),weightSum_eq _ ho hS h₁ (by unfold a; finiteness)]
  have h₀ := hm.shrink ho hu _ hd
  refine ⟨h₀.mul hr',?_,?_⟩
  · refine (fieldNorm_mul_bounded h₀ hr' hh.le k (fun φ => (hj' φ).1)).trans ?_
    rw [mul_left_comm (ENNReal.ofReal b),mul_comm ((2:ℝ≥0∞)^Z.card)]
    refine mul_le_mul_of_nonneg_right (fieldNorm_le_of_jet fun φ => ?_) zero_le
    refine (fieldJet_shrink_le ho hd hu hm h φ).trans ((hjet _).trans ?_)
    rw [← mul_assoc (ENNReal.ofReal b)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (joint_dilation ho hk hs hu hy hz.2 φ)) zero_le
  · have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h₂ := fieldJet_shrink_le ho hd hu hm t 0
    rw [map_zero] at h₂
    rw [mul_left_comm (ENNReal.ofReal b),mul_comm ((2:ℝ≥0∞)^Z.card)]
    exact (fieldJet_mul_le h₀ hr' ht₀ 0).trans
      (mul_le_mul (h₂.trans hb) (hj' 0).2 zero_le zero_le)

end
end ConformalPhi4.BMS.Joint
