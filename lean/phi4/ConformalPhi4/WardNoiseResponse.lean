import ConformalPhi4.WardNoiseParity

/-! Both complete one-mark estimates with a general noise multiplier.
Only the unweighted background enters the two smallness requirements. -/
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

theorem no_noise (M : FluctuationLaw D) : Noise M.P (fun _ => 1) 1 := by
  have := M.probability
  exact ⟨measurable_const,memLp_const _,zero_le_one,by simp⟩

theorem ordinary (z : ℂ) : along ho e D.cov M.P u K w (fun _ => 1) z =
    fun X => (T.J z X).toFun := by
  funext X φ
  by_cases hx : IsPoly L 1 X
  · rw [along,as_fine hx,congrFun (T.formula z) X,fluctuationFor_onFine ho hx _ T.localP]
  · exact (fluct_supported _ _ _ X hx φ).trans (T.support z X hx φ).symm

include H hk ha hh T hc H' hg hd hs hK hw hF hW hT hU hl hβ hsmall hbg h₁ h₂ in
lemma ordinary_small :
    globalFieldNorm L 1 (10+4) (activityRadius c gbar) k (fun X => T.J 0 X) ≤ ENNReal.ofReal (es/2) ∧
    globalZeroNorm L 1 (10+4) (referenceRadius L e) (fun X => T.J 0 X) ≤ ENNReal.ofReal (es/2) := by
  have ha₀ := along_bound H hk ha hh T hc H' (no_noise M) hg hd hs hK hw hF hW hT hU hl hβ hsmall 0
  have hf := ha₀.2.1 h₁ (by simp)
  have ht := ha₀.2.2 h₂ (by simp)
  rw [ordinary T,one_mul] at hf ht
  rw [show (10:ℝ)+4=14 by norm_num]
  exact ⟨hf.trans (ENNReal.ofReal_le_ofReal hbg),ht.trans (ENNReal.ofReal_le_ofReal hbg)⟩

def responsePrice (L : ℕ) (K C es er : ℝ) :=
  (4 * StepLine.extractPrice K C es er) * (4 * price L)

lemma responsePrice_pos (ho : Odd L) (hK : 0 < K₄) (hC : 0 < C₄) (hes : 0 < es) (her : 0 < er) :
    0 < responsePrice L K₄ C₄ es er := by
  have hp := price_pos ho
  unfold responsePrice StepLine.extractPrice; positivity

include H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall hy H₄ S₀ hk' hδ hδ' hu h₄ hC hes her hbg h₁ h₂ in
theorem response_bound :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := ENNReal.ofReal (responsePrice L K₄ C₄ es er * b)
    let F := response T r
    SupportedOnPolymers L 1 F ∧ At (up (L := L) y) F ∧ (∀ X, Regular (F X)) ∧
    globalFieldNorm L 1 10 h k F ≤ a * globalFieldNorm L 0 0 h κ (fun X => w X) ∧
    globalZeroNorm L 1 10 t F ≤ a * (ENNReal.ofReal K₀ * mixedInput w L h t κ) := by
  intro h t a F
  let V := slope ho e D.cov M.P u K w r
  have hoff : At (up (L := L) y) V :=
    slope_off H hk ha hh hc H' hr hg hK hw hy hF hW ho
  obtain ⟨hreg,hf,ht⟩ := slope_bound H hk ha hh T hc H' hr hg hd hs hK hw hy hF hW hT hU hl hβ hsmall
  have hF' := hf h₁
  have hT' := ht h₂
  rw [show (14:ℝ) = 10+4 by norm_num] at hF' hT'
  obtain ⟨hK₁,hK₂⟩ := ordinary_small H hk ha hh T hc H' hg hd hs hK hw hF hW hT hU hl hβ
    hsmall hbg h₁ h₂
  have hs₀ : SupportedOnPolymers L 1 V := slope_support r
  obtain ⟨hf',ht'⟩ := send_bound H₄ hk' ha hc S₀ hδ hδ' hu h₄ hC hes her
    (T.support 0) hs₀ hoff hreg
  have hV₁ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW) hF'
  have hV₂ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hU,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩))) hT'
  have hp : 0 < StepLine.extractPrice K₄ C₄ es er := by unfold StepLine.extractPrice; positivity
  have he : ENNReal.ofReal (4 * StepLine.extractPrice K₄ C₄ es er) *
      ENNReal.ofReal (4*(b*price L)) = a := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold a responsePrice; congr 1; ring
  refine ⟨send_support,send_off (ho := ho) hoff,send_regular H₄ hk' ha hreg ho,?_,?_⟩
  · exact (hf' hK₁ hV₁).trans ((mul_le_mul_of_nonneg_left hF' zero_le).trans_eq
      (by rw [← mul_assoc,he]))
  · exact (ht' hK₂ hV₂).trans ((mul_le_mul_of_nonneg_left hT' zero_le).trans_eq
      (by rw [← mul_assoc,he]))

end
end ConformalPhi4.BMS.Joint
