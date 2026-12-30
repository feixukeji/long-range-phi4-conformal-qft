import ConformalPhi4.WardPairLine
import ConformalPhi4.WardNoiseParity

/-! Simultaneous field reversal with both marks. The ordinary
background seen by the first mark is allowed to change. -/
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
variable {v : ∀ X, Activity σ hσ X} {x : Blk}
  (hv : SupportedOnPolymers L 0 (fun X => v X))
  (hx : ∀ X, x ∉ X → ∀ φ, v X φ = 0)
  (hV : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => v X) ≠ ⊤)
  (hZ : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => v X) ≠ ⊤)
variable {s t : ℂ} {K' : ∀ X, Activity σ hσ X}
  (hK' : SupportedOnPolymers L 0 (fun X => K' X))
  (hF' : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K' X) ≠ ⊤)
  (hkk : ∀ X φ, K X (-φ) = K' X φ)
  (hk₀ : ∀ X φ, K X (-φ) = K X φ)
  (hw₀ : ∀ X φ, w X (-φ) = s * w X φ)
  (hv₀ : ∀ X φ, v X (-φ) = t * v X φ)

include hkk hw₀ in
lemma along_reverse (ho : Odd L) (M : FluctuationLaw D) (r : Sm → ℝ) (z : ℂ)
    (X) (φ : Field σ hσ X) :
    along ho e D.cov M.P u K w r z X (-φ) =
      along ho e D.cov M.P u K' w (fun ζ => r (-ζ)) (z*s) X φ := by
  unfold along
  by_cases h : IsPoly L 1 X
  · rw [as_fine h,as_fine h,map_neg]
    refine onFine_flip M _ _ _ _ _ (fun Y ψ => ?_) _ _
    change K Y (-ψ) + z*w Y (-ψ) = K' Y ψ + z*s*w Y ψ
    rw [hkk,hw₀,mul_assoc]
  rw [fluct_supported _ _ _ X h _,fluct_supported _ _ _ X h _]

lemma post_line (ho : Odd L) (M : FluctuationLaw D) (u : StepInput σ hσ)
    (I V : RemainderData σ hσ) (h : At y V) (s : ℂ) (X) (φ : Field σ hσ X) :
    let f := post L e D.cov M.P u
    f (fun X φ => I X φ + s*V X φ) X φ - f I X φ =
      s * (f (I+V) X φ - f I X φ) := by
  intro f
  have ha : Ins.Comb (y ∈ X) (1-s) s (f (fun X φ => I X φ + s*V X φ) X φ)
      (f I X φ) (f (I+V) X φ) := by
    refine post_affine ho.pos (by ring) (fun Y ψ => ?_) _ _
    simp only [Pi.add_apply]
    exact ⟨fun _ => by ring,fun hn => by simp [h _ hn]⟩
  by_cases hx : y ∈ X
  · rw [ha.1 hx]; ring
  rw [← (ha.2 hx).1,← (ha.2 hx).2,sub_self,mul_zero]

include H hk ha hh hc H' hr hg hw hy hW hK' hF' hkk hw₀ in
theorem raw_reverse (ho : Odd L) (X) (φ : Field σ hσ X) :
    raw ho e D.cov M.P u K w r X (-φ) =
      s * raw ho e D.cov M.P u K' w (fun ζ => r (-ζ)) X φ := by
  let f := along ho e D.cov M.P u K w (fun _ => 1) 0
  let g := along ho e D.cov M.P u K' w (fun _ => 1) 0
  let v := slope ho e D.cov M.P u K w r
  let v' := slope ho e D.cov M.P u K' w (fun ζ => r (-ζ))
  have he (Y) (ψ) : f Y (-ψ) = g Y ψ := by
    simp only [f,g,along_reverse hkk hw₀ ho M,zero_mul]
  have hw' (Y) (ψ) : (f+v) Y (-ψ) = g Y ψ + s*v' Y ψ := by
    simp only [v,v',Pi.add_apply,he,slope,Pi.sub_apply,along_reverse hkk hw₀ ho M,one_mul,zero_mul]
    rw [along_eq H hk ha hh hc H' hr.reverse hg hK' hw hy hF' hW ho s Y ψ]
  have h : At (up (L := L) y) v' := slope_off H hk ha hh hc H' hr.reverse hg hK' hw hy hF' hW ho
  change post L e D.cov M.P u (f+v) X (-φ) - post L e D.cov M.P u f X (-φ) = _
  rw [post_flip (M := M) ho (J := fun Y ψ => g Y ψ + s*v' Y ψ) hw',post_flip (M := M) ho he]
  exact post_line ho M u g v' h s X φ

include H hk ha hh hc H' hr hg hK hw hy hF hW hv hx hV hk₀ hw₀ hv₀ in
theorem crossing_flip (ho : Odd L) (X) (φ : Field σ hσ X) :
    crossing ho e D.cov M.P u K w v r X (-φ) =
      s*t * crossing ho e D.cov M.P u K w v (fun ζ => r (-ζ)) X φ := by
  have h (z : ℂ) (Y) (ψ) : perturb K v z Y (-ψ) = perturb K v (z*t) Y ψ := by
    change K Y (-ψ) + z * v Y (-ψ) = K Y ψ + (z*t) * v Y ψ
    rw [hk₀,hv₀,mul_assoc]
  have h₁ (z) := raw_reverse H hk ha hh hc H' hr hg hw hy hW
    (perturb_supported hK hv (z*t)) (perturb_global hF hV (z*t)) (h z) hw₀ ho X φ
  simp only [crossing,Pi.sub_apply,h₁,one_mul,zero_mul]
  have ht := raw_line H hk ha hh hc H' hr.reverse hg hK hw hF hW hv hx hV ho t X φ
  dsimp only at ht
  rw [← mul_sub,ht,mul_assoc]

end
end ConformalPhi4.BMS.Joint
