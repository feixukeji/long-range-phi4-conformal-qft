import ConformalPhi4.WardNoiseBase
import ConformalPhi4.WardNoiseInside

/-! Linearity in the noise density uses integrability of each occupied
family. The density need not be positive. -/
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
variable {s t : Sm → ℝ} {d : ℝ} (hs' : Noise M.P s d)
  {a c' : ℂ} (heq : ∀ ζ, (t ζ:ℂ) = a*(r ζ:ℂ) + c'*(s ζ:ℂ))

lemma integral_linear {f : Sm → ℂ} {μ : Measure Sm}
    (heq : ∀ ζ, (t ζ:ℂ) = a*(r ζ:ℂ) + c'*(s ζ:ℂ))
    (h₁ : Integrable (fun ζ => (r ζ:ℂ) * f ζ) μ)
    (h₂ : Integrable (fun ζ => (s ζ:ℂ) * f ζ) μ) :
    (∫ ζ, (t ζ:ℂ) * f ζ ∂μ) = a * (∫ ζ, (r ζ:ℂ) * f ζ ∂μ) + c' * (∫ ζ, (s ζ:ℂ) * f ζ ∂μ) := by
  simp only [heq,add_mul,mul_assoc]
  rw [integral_add (h₁.const_mul a) (h₂.const_mul c'),integral_const_mul,integral_const_mul]

include H hk ha hh T hc hf H' hr hg hz he hs' heq in
theorem term_linear (φ : Field σ hσ Z) :
    let f := fun r => weightedTerm ho e D.cov M.P u J r Z τ S φ
    f t = a * f r + c' * f s := by
  intro f
  by_cases h : Ok (Tch L) S
  · have h₁ := weighted_body H hk ha hh T hc J hf τ H' hr hg hz he h φ
    have h₂ := weighted_body H hk ha hh T hc J hf τ H' hs' hg hz he h φ
    simp only [f,weightedTerm,dif_pos hz,wgt,if_pos h,Pi.mul_apply,prod_apply]
    rw [integral_linear heq h₁ h₂]
    ring
  · simp [f,weightedTerm,hz,wgt,h]

include H hk ha hh T hc H' hr hg hK hw hF hW hs' heq in
theorem along_linear (z : ℂ) (X) (φ : Field σ hσ X) :
    let f := fun r => along ho e D.cov M.P u K w r z X φ
    f t = a * f r + c' * f s := by
  intro f
  by_cases hx : IsPoly L 1 X
  · unfold f along fluct
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun S h => term_linear H hk ha hh T hc _
      (perturb_finite hK hw hF hW ho.pos z) 1 H' hr hg hx (mem_filter.mp h).2 hs' heq φ
  · have hn (q) : f q = 0 := fluct_supported _ _ _ X hx φ
    simp [hn]

include H hk ha hh T hc H' hr hg hK hw hy hF hW hs' heq in
theorem response_linear (X) (φ : Field σ hσ X) :
    response T t X φ = a * response T r X φ + c' * response T s X φ := by
  have h₁ := slope_off H hk ha hh hc H' hr hg hK hw hy hF hW ho
  have h₂ := slope_off H hk ha hh hc H' hs' hg hK hw hy hF hW ho
  unfold response
  refine send_linear (ho := ho) h₁ h₂ (fun Y ψ => ?_) X φ
  have ht := along_linear H hk ha hh T hc H' hr hg hK hw hF hW hs' heq
  simp only [slope,Pi.sub_apply]
  have ha₁ := ht 1 Y ψ
  have ha₀ := ht 0 Y ψ
  dsimp only at ha₁ ha₀
  rw [ha₁,ha₀]
  ring

end
end ConformalPhi4.BMS.Joint
