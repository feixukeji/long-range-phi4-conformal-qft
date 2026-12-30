import ConformalPhi4.WardNoiseStar

/-! Weighted integration of a connected compatible family on arbitrary
input data. The source has not yet been confined to the marked term. -/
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

theorem pieces_any (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z)
    (ζ : Sm) (φ : Field σ hσ Z) :
    let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
      (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
    let η := restrictSmooth σ hσ (kids L Z) ζ
    pieces (label J (T.stretchP τ)) S (restrictSmooth σ hσ (occ S) ζ)
      (shrinkField ho (scalingDimension e) (fun _ h => he ▸ mem_supp_cl h) φ) =
      (∏ X ∈ S.toLeft, readSub J X (η+ψ)) *
      ∏ l ∈ S.toRight, τ * (singleWeight u.g u.m ((D.C:E3 → ℝ) 0) l (η+ψ) -
        singleWeight u.g u.m (ctAt L e D.cov) l ψ) := by
  intro ψ η
  have hu := fine_subset ho hz he
  unfold pieces
  conv_lhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
  rw [prod_disjSum]
  refine congrArg₂ (· * ·) (prod_congr rfl fun X hx => ?_) (prod_congr rfl fun l hl => ?_)
  · have hs : X ⊆ occ S := subset_site (mem_toLeft.mp hx)
    have hh : site (.inl X) ⊆ occ S := hs
    rw [piece,dif_pos hh,readSub,dif_pos (hs.trans hu),map_add]
    rfl
  · have hs : l ∈ occ S := mem_union_right _ hl
    have hh : site (.inr l) ⊆ occ S := singleton_subset_iff.mpr hs
    rw [piece,dif_pos hh,singleWeight,dif_pos (hu hs),singleWeight,dif_pos (hu hs),map_add]
    exact congrArg (τ * ·) (T.localP l (kids_level ho (i := 0) hz.2 _ (hu hs))
      (restrictField (singleton_subset_iff.mpr (hu hs)) η)
      (restrictField (singleton_subset_iff.mpr (hu hs)) ψ))


include H hk ha hh hc hf in
theorem product_any (hg : 0 < gbar) (hS : Ok (Tch L) S) (hy : ∀ x ∈ occ S, x.lev = 0) :
    let h := activityRadius c gbar
    Bound h κ (fluctuationStrength L e κ')
      (pieces (Y := occ S) (label J (T.stretchP τ)) S)
      (∏ a ∈ S, charge (fun X => fieldNorm h κ (J X))
        (ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) a) := by
  intro h
  refine product hh.le hk (site_disjoint ho.pos hS) (sites S) fun i hi => ?_
  cases i with
  | inl X => exact translation hk ha (hf X)
  | inr l => exact T.joint_P H hk ha hg hc τ l (hy l (mem_union_right _ (mem_toRight.mpr hi)))

def weightedTerm (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (J : ∀ X, Activity σ hσ X) (r : Sm → ℝ) (Z : Finset Blk) (τ : ℂ)
    (S : Finset Label) (φ : Field σ hσ Z) :=
  if hz : IsPoly L 1 Z then
    let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
      (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
    wgt (up (L := L)) (Tch L) (kids L (nb Z))
      (fun a : Sm → ℂ => ∫ ζ, (r ζ:ℂ) * a ζ ∂μ)
      (fun l => singleWeight u.g u.m (ctAt L e D) l ψ)
      (fun X ζ => readSub J X (restrictSmooth σ hσ _ ζ + ψ))
      (fun l ζ => τ * (singleWeight u.g u.m (D.C 0) l (restrictSmooth σ hσ _ ζ + ψ) -
        singleWeight u.g u.m (ctAt L e D) l ψ)) S
  else 0

variable {K₃ C₃ G₃ γ₃ p₃ : ℝ}
  (H' : LocalEstimates K₁ K₃ Kv C₃ A (2*κ) (2*κ') c γ₃ G₃ σ L hσ e gbar p₃ D M)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  {k : ℝ} (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
  (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z) (hS : Ok (Tch L) S)

include T hz he hS in
lemma weightedTerm_eq (r : Sm → ℝ) :
    weightedTerm ho e D.cov M.P u J r Z τ S =
      fun φ => average M.P r (pieces (label J (T.stretchP τ)) S)
          (shrinkField ho (scalingDimension e) (fun _ h => he ▸ mem_supp_cl h) φ) *
        uncovered L e D.cov u.g u.m (occ S) φ := by
  have hu : units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
    ext x
    rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
    exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩
  funext φ
  simp only [weightedTerm,dif_pos hz,wgt,if_pos hS,he,hu,Extraction.wt,Pi.mul_apply,prod_apply]
  rw [uncovered_eq ho e D.cov _ _ hz.2 (fine_subset ho hz he)]
  exact congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ =>
    congrArg ((r ζ:ℂ) * ·) (pieces_any T J τ hz he ζ φ).symm))

include H H' hk ha hh T hc hf hr hg hz he hS in
theorem weighted_body (φ : Field σ hσ Z) :
    let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
      (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
    Integrable (fun ζ => (r ζ:ℂ) *
      ((∏ X ∈ S.toLeft, readSub J X (restrictSmooth σ hσ _ ζ + ψ)) *
      ∏ l ∈ S.toRight, τ * (singleWeight u.g u.m ((D.C:E3 → ℝ) 0) l
        (restrictSmooth σ hσ _ ζ + ψ) - singleWeight u.g u.m (ctAt L e D.cov) l ψ))) M.P := by
  intro ψ
  have hy : ∀ x ∈ occ S, x.lev = 0 :=
    fun x hx => kids_level ho (i := 0) hz.2 x (fine_subset ho hz he hx)
  have hp := product_any H hk ha hh T hc J hf τ hg hS hy
  have hi := (weighted_regular H' hk ha hh hy hr hp).1
      (shrinkField ho (scalingDimension e) (fun _ h => he ▸ mem_supp_cl h) φ)
  refine hi.congr (ae_of_all _ fun ζ => ?_)
  exact congrArg ((r ζ:ℂ) * ·) (pieces_any T J τ hz he ζ φ)

end
end ConformalPhi4.BMS.Joint
