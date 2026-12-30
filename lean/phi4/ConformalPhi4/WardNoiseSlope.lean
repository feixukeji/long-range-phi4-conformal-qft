import ConformalPhi4.WardNoiseLine

/-! The marked coefficient of a weighted fluctuation, before extraction. -/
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
variable (hK : SupportedOnPolymers L 0 (fun X => K X))
  (hw : SupportedOnPolymers L 0 (fun X => w X))
  (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
  (hF : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K X) ≠ ⊤)
  (hW : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (hT : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => K X) ≠ ⊤)
  (hU : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
open Step
attribute [local irreducible] Dg
variable (hl : (4096:ℝ)^9 ≤ L) {β : ℝ} (hβ : 0 < β)
  (hsmall : Dg L * (price L * β) ≤ 1)

include H hk ha hh hc H' hr hg hK hw hy hF hW in
theorem along_eq (ho : Odd L) (z : ℂ) (X) (φ : Field σ hσ X) :
    along ho e D.cov M.P u K w r z X φ - along ho e D.cov M.P u K w r 0 X φ =
      z * (along ho e D.cov M.P u K w r 1 X φ - along ho e D.cov M.P u K w r 0 X φ) := by
  have h := along_affine H hk ha hh hc H' hr hg hK hw hy hF hW ho z X φ
  by_cases hx : up (L := L) y ∈ X
  · have he := h.1 hx
    dsimp only at he
    rw [he]; ring
  · have h₀ := (h.2 hx).1
    have h₁ := ((along_affine H hk ha hh hc H' hr hg hK hw hy hF hW ho 1 X φ).2 hx).1
    dsimp only at h₀ h₁
    rw [h₀,h₁,sub_self,mul_zero]

include H hk ha hh hc H' hr hg hK hw hy hF hW in
theorem slope_off (ho : Odd L) (X) (hx : up (L := L) y ∉ X) (φ : Field σ hσ X) :
    slope ho e D.cov M.P u K w r X φ = 0 :=
  sub_eq_zero.mpr (((along_affine H hk ha hh hc H' hr hg hK hw hy hF hW ho 1 X φ).2 hx).1)

lemma slope_support (r : Sm → ℝ) :
    SupportedOnPolymers L 1 (slope ho e D.cov M.P u K w r) := by
  intro X hx φ
  rw [slope,Pi.sub_apply,Pi.sub_apply,along,along,fluct_supported _ _ _ X hx φ,
    fluct_supported _ _ _ X hx φ,sub_zero]

include H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall hy in
theorem slope_bound :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := slope ho e D.cov M.P u K w r
    let a := totalCost L h t κ K₀ CL gbar K 1
    let v := ENNReal.ofReal (4*(b*price L))
    (∀ X, Regular (F X)) ∧
      (a.1 ≤ ENNReal.ofReal (β/2) →
        globalFieldNorm L 1 14 h k F ≤ v * globalFieldNorm L 0 0 h κ (fun X => w X)) ∧
      (a.2 ≤ ENNReal.ofReal (β/2) →
        globalZeroNorm L 1 14 t F ≤ v * (ENNReal.ofReal K₀ * mixedInput w L h t κ)) := by
  intro h t F a v
  have hc' := along_bound H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall
  have h₁ (z) := (hc' z).1
  have h₂ := along_eq H hk ha hh hc H' hr hg hK hw hy hF hW ho
  have h₃ := mul_nonneg hr.nn (price_pos ho).le
  have hu : ENNReal.ofReal K₀ * mixedInput w L h t κ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hU,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩)
  exact ⟨fun X => (h₁ 1 X).sub (h₁ 0 X),
    fun hx => line_cost (h := h) (q := some k) hβ hW h₃ _ h₁ h₂ (fun z => (hc' z).2.1 hx),
    fun hx => line_cost (h := t) (q := none) hβ hu h₃ _ h₁ h₂ (fun z => (hc' z).2.2 hx)⟩

end
end ConformalPhi4.BMS.Joint
