import ConformalPhi4.WardNoiseCentered

/-! The centered estimate after extraction for a single pure mark. -/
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
variable {K₄ C₄ G₄ γ₄ cL es er δ η : ℝ}
  (H₄ : LocalEstimates K₁ K₄ Kv C₄ A k κ' c γ₄ G₄ σ L hσ e gbar 10 D M)
  (S₀ : StepEstimates K₁ K₄ C₄ A k κ' c cL es er σ L hσ ho e gbar 10 η D M)
  (hk' : 0 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A k c e gbar δ η u)
  (h₄ : 0 < K₄) (hC : 0 < C₄) (hes : 0 < es) (her : 0 < er)
  (hbg : price L * β ≤ es/2)
  (h₁ : (totalCost L (activityRadius c gbar) (referenceRadius L e) κ K₀ CL gbar K 1).1 ≤
    ENNReal.ofReal (β/2))
  (h₂ : (totalCost L (activityRadius c gbar) (referenceRadius L e) κ K₀ CL gbar K 1).2 ≤
    ENNReal.ofReal (β/2))

local notation "parentY" => up (L := L) y
variable (hy₀ : y.lev = 0)
  (hoff : ∀ X, X ≠ {y} → (w X).toFun = fun _ => 0)
  (hat : ∀ φ, w {y} φ = Complex.exp (-potential Set.univ u.g u.m ((D.C : E3 → ℝ) 0) φ))
  (hmean : ∫ ζ, (r ζ:ℂ) ∂M.P = 0)

include H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall hy H₄ S₀ hk' hδ hδ' hu h₄ hC hes her hbg h₁ h₂ hy₀ hoff hat hmean in
theorem pure_response (hCL : 0 < CL) {d : ℝ} (hd₀ : 0 < d) (hd' : d ≤ 1/2) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := (totalCost L h t κ K₀ CL gbar K 1).2
    a ≤ ENNReal.ofReal (d*β/3) →
    globalZeroNorm L 1 10 t (response T r) ≤
      ENNReal.ofReal (4 * StepLine.extractPrice K₄ C₄ es er) *
      (ENNReal.ofReal (isolatedPrice L * b * (CL*gbar)) +
        ENNReal.ofReal (16*(b*price L)*d) * (ENNReal.ofReal K₀ * mixedInput w L h t κ)) := by
  intro h t a hgate
  let V := slope ho e D.cov M.P u K w r
  let Q := naked ho e D.cov M.P u K w r
  have hv : At (up (L := L) y) V :=
    slope_off H hk ha hh hc H' hr hg hK hw hy hF hW ho
  obtain ⟨hreg,_,ht⟩ := slope_bound H hk ha hh T hc H' hr hg hd hs hK hw hy hF hW hT hU hl hβ hsmall
  have hT' := ht h₂
  rw [show (14:ℝ) = 10+4 by norm_num] at hT'
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hU,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩))) hT'
  have hK₂ := (ordinary_small H hk ha hh T hc H' hg hd hs hK hw hF hW hT hU hl hβ
    hsmall hbg h₁ h₂).2
  refine ((send_bound H₄ hk' ha hc S₀ hδ hδ' hu h₄ hC hes her
    (T.support 0) (slope_support r) hv hreg).2 hK₂ hf).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  obtain ⟨hq,hb⟩ := naked_bound H hk ha hh T hc H' hr hg hd hy₀ hoff hat hmean hCL
  have hadd := globalCost_sum (L := L) (F := Q) (G := V - Q) 14 t none
    (fun X hx => (hq X hx).fixed.smooth 0)
    (fun X hx => ((hreg X).sub (hq X hx)).fixed.smooth 0)
  rw [add_sub_cancel] at hadd
  rw [show (10:ℝ)+4 = 14 by norm_num]
  exact hadd.trans (add_le_add hb
    (attachment_bound H hk ha hh T hc H' hr hg hd hs hK hw hy hF hW hT hU hl hβ hsmall hd₀ hd' hgate))

end
end ConformalPhi4.BMS.Joint
