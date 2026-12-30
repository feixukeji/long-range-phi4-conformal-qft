import ConformalPhi4.WardNoiseLinear
import ConformalPhi4.WardNoiseMoment
import ConformalPhi4.WardFieldParity

/-! A simultaneous flip of both fields replaces the source by its
negative. The projection of the difference on the original parity is
the result of using the even part of the noise weight. -/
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
variable {s : ℂ} (hk₀ : ∀ X φ, K X (-φ) = K X φ) (hw₀ : ∀ X φ, w X (-φ) = s * w X φ)

lemma onFine_flip (M : FluctuationLaw D) (r : Sm → ℝ) (g m : ℂ) (c ct : ℝ)
    {I J : ∀ X, Activity σ hσ X} (h : ∀ X φ, I X (-φ) = J X φ)
    (Z) (φ : Field σ hσ (kids L Z)) :
    onFine L M.P r g m c ct I Z (-φ) =
      onFine L M.P (fun ζ => r (-ζ)) g m c ct J Z φ := by
  have hh (X) (ψ : Field σ hσ (kids L Z)) : readSub I X (-ψ) = readSub J X ψ := by
    simp only [readSub,map_neg,h]
  unfold onFine Reblock.𝒮 Extraction.act
  refine sum_congr rfl fun 𝒜 _ => ?_
  unfold Reblock.wgt
  split_ifs
  · simp only [Pi.mul_apply,Finset.prod_apply,singleWeight_neg]
    rw [M.integral_flip]
    simp only [map_neg,← neg_add,hh,singleWeight_neg]
  · rfl

include hk₀ hw₀ in
lemma along_flip (ho : Odd L) (M : FluctuationLaw D) (r : Sm → ℝ) (z : ℂ)
    (X) (φ : Field σ hσ X) :
    along ho e D.cov M.P u K w r z X (-φ) =
      along ho e D.cov M.P u K w (fun ζ => r (-ζ)) (z*s) X φ := by
  unfold along
  by_cases hx : IsPoly L 1 X
  · rw [as_fine hx,as_fine hx,map_neg]
    refine onFine_flip M _ _ _ _ _ (fun Y ψ => ?_) _ _
    change K Y (-ψ) + z*w Y (-ψ) = K Y ψ + z*s*w Y ψ
    rw [hk₀,hw₀,mul_assoc]
  · rw [fluct_supported _ _ _ X hx _,fluct_supported _ _ _ X hx _]

include hk₀ in
lemma base_even (X) (φ : Field σ hσ X) : T.J 0 X (-φ) = T.J 0 X φ := by
  rw [congrFun (T.formula 0) X]
  by_cases hx : IsPoly L 1 X
  · rw [fluctuationFor_onFine ho hx _ T.localP,fluctuationFor_onFine ho hx _ T.localP,map_neg]
    exact onFine_neg M _ _ _ _ (fun Y ψ => by simp [perturb,Activity.add,Activity.smul,hk₀]) X _
  · simp [fluctuationFor,hx]

include H hk ha hh hc H' hr hg hK hw hy hF hW hk₀ hw₀ in
theorem slope_flip (ho : Odd L) (X) (φ : Field σ hσ X) :
    slope ho e D.cov M.P u K w r X (-φ) =
      s * slope ho e D.cov M.P u K w (fun ζ => r (-ζ)) X φ := by
  simp only [slope,Pi.sub_apply,along_flip hk₀ hw₀ ho M,one_mul,zero_mul]
  exact along_eq H hk ha hh hc H' hr.reverse hg hK hw hy hF hW ho s X φ

lemma post_flip (ho : Odd L) {I J : RemainderData σ hσ} (h : ∀ X φ, I X (-φ) = J X φ)
    (Z) (φ : Field σ hσ Z) :
    post L e D.cov M.P u I Z (-φ) = post L e D.cov M.P u J Z φ := by
  simp only [post,coarsePotential,stepF₁,map_neg,potential_neg MeasurableSet.univ,extractF₁_neg ho,h]

include H hk ha hh hc H' hr hg hK hw hy hF hW hk₀ hw₀ in
theorem response_flip (X) (φ : Field σ hσ X) :
    response T r X (-φ) = s * response T (fun ζ => r (-ζ)) X φ := by
  let q := fun ζ => r (-ζ)
  let V := slope ho e D.cov M.P u K w q
  have he (z : ℂ) :
      push L e D.cov M.P u (T.J 0) (slope ho e D.cov M.P u K w r) z X (-φ) =
        push L e D.cov M.P u (T.J 0) V (z*s) X φ := by
    unfold push V q
    refine post_flip ho (fun Y ψ => ?_) _ _
    simp only [base_even T hk₀,slope_flip H hk ha hh hc H' hr hg hK hw hy hF hW hk₀ hw₀ ho,mul_assoc]
  have hoff : At (up (L := L) y) V :=
    slope_off H hk ha hh hc H' hr.reverse hg hK hw hy hF hW ho
  rw [response,send,Pi.sub_apply,Pi.sub_apply,he,he,one_mul,zero_mul]
  exact push_eq (ho := ho) (M := M) (u := u) (K := T.J 0) hoff s X φ

include H hk ha hh hc H' hg hK hw hy hF hW hk₀ hw₀ in
theorem response_even {j : E3 → ℝ}
    (h₁ : Noise M.P (Source.err M.P (FluctuationLaw.smearSource j) 1) b)
    (hs : s = 1 ∨ s = -1) (X) (φ : Field σ hσ X) :
    let E := response T (Source.err M.P (FluctuationLaw.smearSource j) 1)
    (E X φ + s * E X (-φ))/2 =
      response T (Source.evenErr M.P (FluctuationLaw.smearSource j)) X φ := by
  intro E
  have h₂ : s*s = 1 := by rcases hs with rfl|rfl <;> norm_num
  have h₃ (ζ : Sm) : (Source.evenErr M.P (FluctuationLaw.smearSource j) ζ : ℂ) =
      1/2*(Source.err M.P (FluctuationLaw.smearSource j) 1 ζ:ℂ) +
      1/2*(Source.err M.P (FluctuationLaw.smearSource j) 1 (-ζ):ℂ) := by
    rw [FluctuationLaw.err_neg,Source.evenErr]
    push_cast; ring
  unfold E
  rw [response_flip H hk ha hh T hc H' h₁ hg hK hw hy hF hW hk₀ hw₀,
    response_linear H hk ha hh T hc H' h₁ hg hK hw hy hF hW h₁.reverse h₃,
    ← mul_assoc s s,h₂]
  ring

end
end ConformalPhi4.BMS.Joint
