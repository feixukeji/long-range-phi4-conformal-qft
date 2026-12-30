import ConformalPhi4.WardPairFlip
import ConformalPhi4.WardPairFactor

/-! Linear superposition in the noise and the even part of the
difference between the two-mark kernels with and without a source. -/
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
variable {r' r'' : Sm → ℝ} {b' : ℝ} (hr' : Noise M.P r' b')
    {a c' : ℂ} (heq : ∀ ζ, (r'' ζ:ℂ) = a * (r ζ:ℂ) + c' * (r' ζ:ℂ))

include H hk ha hh hc H' hr hg hd hK hw hy hF hW hv hV hr' heq in
theorem crossing_noise (ho : Odd L) (X) (φ : Field σ hσ X) :
    let f := fun r => crossing ho e D.cov M.P u K w v r X φ
    f r'' = a*f r + c'*f r' := by
  intro f
  have h (z : ℂ) :
      raw ho e D.cov M.P u (perturb K v z) w r'' X φ =
      a * raw ho e D.cov M.P u (perturb K v z) w r X φ +
      c' * raw ho e D.cov M.P u (perturb K v z) w r' X φ := by
    have hs := perturb_supported hK hv z
    have hf := perturb_global hF hV z
    obtain ⟨T⟩ := H.stepLine (u := u) hk ha ho hd hg hh hc hs hw hf hW hy
    simp only [raw_eq T]
    exact response_linear H hk ha hh T hc H' hr hg hs hw hy hf hW hr' heq X φ
  simp only [f,crossing,Pi.sub_apply,h]
  ring

open FluctuationLaw Source
variable {j : E3 → ℝ}

include H hk ha hh hc H' hg hd hK hw hy hF hW hv hV in
theorem crossing_change (ho : Odd L) (hj : Ward1.BC j) :
    let f := crossing ho e D.cov M.P u K w v
    f (factor M.P (smearSource j) 1) - f (fun _ => 1) = f (err M.P (smearSource j) 1) := by
  intro f
  have he (ζ) : (err M.P (smearSource j) 1 ζ : ℂ) =
      1 * (factor M.P (smearSource j) 1 ζ:ℂ) + (-1) * ((fun _ : Sm => (1:ℝ)) ζ:ℂ) := by
    simp [err,sub_eq_add_neg]
  funext X φ
  have h := crossing_noise H hk ha hh hc H' (factor_noise M hj le_rfl) hg hd hK hw hy hF hW
    hv hV (no_noise M) he ho X φ
  simpa only [f,Pi.sub_apply,one_mul,neg_one_mul,sub_eq_add_neg] using h.symm

include H hk ha hh hc H' hg hd hK hw hy hF hW hv hx hV hk₀ hw₀ hv₀ in
theorem crossing_even (ho : Odd L) (hj : Ward1.BC j) (hst : (s*t)*(s*t) = 1)
    (X) (φ : Field σ hσ X) :
    let f := crossing ho e D.cov M.P u K w v
    let a := f (err M.P (smearSource j) 1)
    (a X φ + (s*t) * a X (-φ))/2 = f (evenErr M.P (smearSource j)) X φ := by
  intro f a
  have h₁ := (source_noise M hj le_rfl).1
  have h₂ (ζ : Sm) : (evenErr M.P (smearSource j) ζ : ℂ) =
      1/2*(err M.P (smearSource j) 1 ζ:ℂ) + 1/2*(err M.P (smearSource j) 1 (-ζ):ℂ) := by
    rw [FluctuationLaw.err_neg,evenErr]
    push_cast; ring
  unfold a f
  have hn := crossing_noise H hk ha hh hc H' h₁ hg hd hK hw hy hF hW hv hV h₁.reverse h₂ ho X φ
  dsimp only at hn
  rw [crossing_flip H hk ha hh hc H' h₁ hg hK hw hy hF hW hv hx hV hk₀ hw₀ hv₀ ho,
    hn,← mul_assoc (s*t) (s*t),hst]
  ring

end
end ConformalPhi4.BMS.Joint
