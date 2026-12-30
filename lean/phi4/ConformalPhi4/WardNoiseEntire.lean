import ConformalPhi4.WardNoiseResponse

/-! Weighted holomorphic line for the ordinary attachments. Only the
ordinary labels and the P factors see the auxiliary parameter. -/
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

def stretched (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (r : Sm → ℝ) (τ z : ℂ) :=
  fluct ho e D μ u (paint K w τ z) r τ

def naked (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (r : Sm → ℝ) :=
  stretched ho e D μ u K w r 0 1

lemma stretched_one (r : Sm → ℝ) (z : ℂ) :
    stretched ho e D.cov M.P u K w r 1 z = along ho e D.cov M.P u K w r z := by
  have he : paint K w 1 z = perturb K w z := by
    funext X
    have h : (K X).smul (1:ℂ) = K X := by cases K X; simp only [Activity.smul,one_smul]
    rw [paint,h,perturb]
  rw [stretched,he,along]

include H hk ha hh hc H' hr hg hK hw hF hW in
lemma noise_product (ho : Odd L) (hY : ∀ x ∈ Y, x.lev = 0) (hsub : occ S ⊆ Y)
    (hS : Ok (Tch L) S) (ct : ℝ) (z : ℂ) :
    EntireJet 9 (fun τ (φ : Field σ hσ Y) =>
      ∫ ζ, (r ζ:ℂ) * (τ^S.toRight.card * productAt (paint K w τ z) S u.g u.m
        ((D.C:E3 → ℝ) 0) ct φ ζ) ∂M.P) := by
  let f := fun U (φ : Field σ hσ Y) ζ =>
    (r ζ:ℂ) * productAt (colour K w U) S u.g u.m ((D.C:E3 → ℝ) 0) ct φ ζ
  have hi (U) : RegularIntegral M.P (f U) := by
    have hb (X) : fieldNorm (activityRadius c gbar) κ (colour K w U X) ≠ ⊤ := by
      unfold colour
      split
      · exact supported_finite ho.pos hK hF X
      · exact supported_finite ho.pos hw hW X
    have h := H.compatible_regular hk ha hg hc hY hh (colour K w U) (fun X _ => hb X)
      hr.meas (hr.local H' hk ha hY) hsub ho.pos hS ct
    simpa only [f,productAt,mul_assoc] using h
  have he (τ : ℂ) (φ : Field σ hσ Y) :
      (∫ ζ, (r ζ:ℂ) * (τ^S.toRight.card * productAt (paint K w τ z) S u.g u.m
        ((D.C:E3 → ℝ) 0) ct φ ζ) ∂M.P) =
      ∑ U ∈ S.toLeft.powerset, BMS.price S U z τ * ∫ ζ, f U φ ζ ∂M.P := by
    simp_rw [colour_expansion,mul_sum,mul_left_comm (↑(r _) : ℂ) (BMS.price _ _ _ _)]
    rw [integral_finsetSum _ (fun U _ => ((hi U).1 φ).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [he]
  refine EntireJet.sum _ fun U _ => (EntireJet.scalar (a := BMS.price S U z) ?_).mul (hi U).2.fixed
  unfold BMS.price; fun_prop

include H hk ha hh hc H' hr hg hz hK hw hF hW in
theorem stretched_entire (ho : Odd L) (z : ℂ) :
    EntireJet 9 (fun τ => stretched ho e D.cov M.P u K w r τ z Z) := by
  have hY := kids_level ho (i := 0) hz.2
  let ct := ctAt L e D.cov
  let V := Field σ hσ (kids L Z)
  have hv (l) : Regular (fun φ : V => singleWeight u.g u.m ct l φ) := by
    by_cases hl : l ∈ kids L Z
    · exact singleWeight_regular _ _ _ hl (H.traceBound hk (i := 0) (by simpa using hY l hl) ha)
    · simp only [singleWeight,dif_neg hl]; exact Regular.const _
  let hu : ∀ x ∈ kids L Z, up (L := L) x ∈ Z :=
    fun _ h => (mem_kids ho (i := 0) hz.2).mp h
  let T₀ : Field σ hσ Z →L[ℝ] V := ⟨_,continuous_shrinkField ho hu (scalingDimension e)⟩
  unfold stretched fluct
  refine EntireJet.sum _ fun S hS => ?_
  have he := (mem_filter.mp hS).2
  unfold weightedTerm
  by_cases h : Ok (Tch L) S
  · simp only [dif_pos hz,wgt,if_pos h,Pi.mul_apply,prod_apply,prod_mul_distrib,prod_const]
    have hi := noise_product H hk ha hh hc H' hr hg hK hw hF hW ho hY (fine_subset ho hz he) h ct z
    simp only [productAt,mul_left_comm (_ ^ S.toRight.card : ℂ)] at hi
    exact (hi.mul (Regular.prod _ (fun l _ => hv l)).fixed).pull T₀
  · simp only [dif_pos hz,wgt,if_neg h]; exact EntireJet.fixed contDiff_const

end
end ConformalPhi4.BMS.Joint
