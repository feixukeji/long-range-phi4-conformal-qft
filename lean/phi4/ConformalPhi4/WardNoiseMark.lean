import ConformalPhi4.WardNoiseResponse

/-! Linearity in the activity at fixed noise, also for distinct
witnesses of the same unperturbed fluctuation. -/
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
variable {w₁ w₂ : ∀ X, Activity σ hσ X}
  (T₁ : StepLine M ho u K w₁ y) (T₂ : StepLine M ho u K w₂ y)
  (hw₁ : SupportedOnPolymers L 0 (fun X => w₁ X))
  (hw₂ : SupportedOnPolymers L 0 (fun X => w₂ X))
  (hy₁ : ∀ X, y ∉ X → ∀ φ, w₁ X φ = 0)
  (hy₂ : ∀ X, y ∉ X → ∀ φ, w₂ X φ = 0)
  (hf₁ : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w₁ X) ≠ ⊤)
  (hf₂ : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w₂ X) ≠ ⊤)
  {a a' : ℂ} (heq : ∀ X φ, w X φ = a*w₁ X φ + a'*w₂ X φ)

lemma activities_ext {U V : ∀ X, Activity σ hσ X}
    (h : (fun X => (U X).toFun) = fun X => (V X).toFun) : U = V := by
  funext X
  have hX := congrFun h X
  change (U X).toFun = (V X).toFun at hX
  generalize U X = f at hX ⊢
  generalize V X = g at hX ⊢
  cases f; cases g
  simp_all only [Activity.mk.injEq]

lemma ordinary_same : T.J 0 = T₁.J 0 := by
  apply activities_ext
  rw [← ordinary T,← ordinary T₁,along,along]
  have h : perturb K w 0 = perturb K w₁ 0 := by
    apply activities_ext; funext X φ; simp [perturb,Activity.add,Activity.smul]
  rw [h]

include H hk ha hh hc H' hr hg hK hF hw₁ hw₂ hy₁ hy₂ hf₁ hf₂ heq in
theorem slope_mark (ho : Odd L) (Z) (φ : Field σ hσ Z) :
    let f v := slope ho e D.cov M.P u K v r Z φ
    f w = a*f w₁ + a'*f w₂ := by
  intro f
  by_cases hz : IsPoly L 1 Z
  swap
  · have hh (v) : f v = 0 := slope_support r Z hz φ
    simp [hh]
  let g v z := along ho e D.cov M.P u K v r z Z φ
  have h (z : ℂ) : g w z = (1/2)*g w₁ (2*a*z) + (1/2)*g w₂ (2*a'*z) := by
    have hline : LineAt y (1/2) (1/2) (perturb K w z)
        (perturb K w₁ (2*a*z)) (perturb K w₂ (2*a'*z)) := by
      intro X x
      change Ins.Comb _ _ _ (K X x + z*w X x) (K X x + (2*a*z)*w₁ X x)
        (K X x + (2*a'*z)*w₂ X x)
      rw [heq]
      exact ⟨fun _ => by ring,fun h => by simp [hy₁ _ h,hy₂ _ h]⟩
    have hc' : Ins.Comb (up (L := L) y ∈ Z) (1/2) (1/2) (g w z)
        (g w₁ (2*a*z)) (g w₂ (2*a'*z)) := by
      simp only [g,along,as_fine hz]
      exact H.affine_fine ho hz hk ha hg hc hh hline (by norm_num)
        (perturb_finite hK hw₁ hF hf₁ ho.pos _) (perturb_finite hK hw₂ hF hf₂ ho.pos _)
        hr.meas (hr.local H' hk ha (kids_level ho (i := 0) hz.2)) _ _
    by_cases hx : up (L := L) y ∈ Z
    · exact hc'.1 hx
    rw [← (hc'.2 hx).1,← (hc'.2 hx).2]
    ring
  have h₁ := along_eq H hk ha hh hc H' hr hg hK hw₁ hy₁ hF hf₁ ho (2*a) Z φ
  have h₂ := along_eq H hk ha hh hc H' hr hg hK hw₂ hy₂ hF hf₂ ho (2*a') Z φ
  change g w 1 - g w 0 = a*(g w₁ 1 - g w₁ 0) + a'*(g w₂ 1 - g w₂ 0)
  rw [h,h,mul_one,mul_one,mul_zero,mul_zero]
  unfold g
  linear_combination h₁/2 + h₂/2

include H hk ha hh hc H' hr hg hK hF hw₁ hw₂ hy₁ hy₂ hf₁ hf₂ heq in
theorem response_mark (Z) (φ : Field σ hσ Z) :
    response T r Z φ = a * response T₁ r Z φ + a' * response T₂ r Z φ := by
  have h₁ := slope_off H hk ha hh hc H' hr hg hK hw₁ hy₁ hF hf₁ ho
  have h₂ := slope_off H hk ha hh hc H' hr hg hK hw₂ hy₂ hF hf₂ ho
  unfold response
  rw [← ordinary_same T T₁,← ordinary_same T T₂]
  exact send_linear (ho := ho) h₁ h₂
    (slope_mark H hk ha hh hc H' hr hg hK hF hw₁ hw₂ hy₁ hy₂ hf₁ hf₂ heq ho) Z φ

end
end ConformalPhi4.BMS.Joint
