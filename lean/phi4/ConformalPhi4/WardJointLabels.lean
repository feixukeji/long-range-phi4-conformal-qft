import ConformalPhi4.WardJointFactor

/-! Fine supports of the two sorts of labels. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster
namespace Joint
abbrev Label := Finset Blk ⊕ Blk

def site : Label → Finset Blk := Sum.elim id (fun x => {x})

variable {S : Finset Label} {ho : Odd L}

theorem sites (S : Finset Label) : S.biUnion site = occ S := by
  ext l
  rw [mem_biUnion,occ,mem_union,mem_U]
  constructor
  · rintro ⟨X|x,hi,h⟩
    · exact Or.inl ⟨X,mem_toLeft.mpr hi,h⟩
    · have h' : l = x := mem_singleton.mp h
      exact Or.inr (h'.symm ▸ mem_toRight.mpr hi)
  · rintro (⟨X,hX,hl⟩|h)
    · exact ⟨_,mem_toLeft.mp hX,hl⟩
    · exact ⟨_,mem_toRight.mp h,mem_singleton_self _⟩

theorem site_disjoint (hl : 1 ≤ L) (hc : Ok (Tch L) S) :
    (↑S : Set Label).PairwiseDisjoint site := by
  intro a ha b hb hn
  rcases a with X|x <;> rcases b with Y|y
  · exact apart_disjoint (tch_refl hl)
      (hc.1 X (mem_toLeft.mpr ha) Y (mem_toLeft.mpr hb) (fun h => hn (h ▸ rfl)))
  · exact disjoint_singleton_right.mpr (fun h => disjoint_left.mp hc.2
      (mem_toRight.mpr hb) (mem_U.mpr ⟨_,mem_toLeft.mpr ha,h⟩))
  · exact disjoint_singleton_left.mpr (fun h => disjoint_left.mp hc.2
      (mem_toRight.mpr ha) (mem_U.mpr ⟨_,mem_toLeft.mpr hb,h⟩))
  · exact disjoint_singleton.mpr (fun h => hn (h ▸ rfl))

theorem fine_subset (ho : Odd L) (hz : IsPoly L 1 Z)
    (he : supp (cl (up (L := L))) S = Z) : occ S ⊆ kids L Z :=
  fun _ h => (mem_kids ho (i := 0) hz.2).mpr (he ▸ mem_supp_cl h)

lemma subset_site {i : Label} (hi : i ∈ S) : site i ⊆ occ S := by
  rw [← sites]; exact fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩

def label (K : ∀ X, Activity σ hσ X) (P : ∀ l : Blk, DoubleActivity σ hσ {l}) :
    ∀ i : Label, Kernel σ hσ (site i)
  | .inl X => fun ζ => ((K X).shift ζ).toFun
  | .inr l => fun ζ => (P l ζ).toFun

def charge (k : Finset Blk → ℝ≥0∞) (p : ℝ≥0∞) : Label → ℝ≥0∞ := Sum.elim k (fun _ => p)

def weight (k : Finset Blk → ℝ) (p : ℝ) (a : Label) : ℝ :=
  2^(site a).card * Sum.elim k (fun _ => p) a

lemma prod_weight (hl : 1 ≤ L) (hc : Ok (Tch L) S) {k : Finset Blk → ℝ}
    (hk : ∀ X, 0 ≤ k X) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (∏ a ∈ S, weight k d a) = (2:ℝ≥0∞)^(occ S).card *
      ∏ i ∈ S, charge (fun X => ENNReal.ofReal (k X)) (ENNReal.ofReal d) i := by
  have hn (i : Label) : 0 ≤ Sum.elim k (fun _ => d) i := by cases i; exact hk _; exact hd
  unfold weight
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← card_biUnion (site_disjoint hl hc),sites,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ => by cases i <;> rfl)

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
variable {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y)

def paintCost (h κ : ℝ) (K w : ∀ X, Activity σ hσ X) (τ z : ℂ) (X : Finset Blk) :=
  fieldNorm h κ (paint K w τ z X)

include H hk ha hh in
theorem label_product (hg : 0 < gbar) (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hS : Ok (Tch L) S) (hY : ∀ x ∈ occ S, x.lev = 0)
    (τ z : ℂ) (hf : ∀ X, paintCost (activityRadius c gbar) κ K w τ z X ≠ ⊤) :
    let h := activityRadius c gbar
    Bound h κ (fluctuationStrength L e κ')
      (pieces (Y := occ S) (label (paint K w τ z) (T.stretchP τ)) S)
      (∏ a ∈ S, charge (paintCost h κ K w τ z)
        (ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) a) := by
  intro h
  refine product hh.le hk (site_disjoint ho.pos hS) (sites S) fun i hi => ?_
  cases i with
  | inl X => exact translation hk ha (hf X)
  | inr l =>
    exact T.joint_P H hk ha hg hc τ l (hY l (mem_union_right _ (mem_toRight.mpr hi)))


theorem pieces_eq (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z)
    (τ z : ℂ) (ζ : Sm) (φ : Field σ hσ Z) :
    let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
      (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
    let η := restrictSmooth σ hσ (kids L Z) ζ
    pieces (label (paint K w τ z) (T.stretchP τ)) S (restrictSmooth σ hσ (occ S) ζ)
      (shrinkField ho (scalingDimension e) (fun _ h => he ▸ mem_supp_cl h) φ) =
      (∏ X ∈ S.toLeft, readSub (paint K w τ z) X (η+ψ)) *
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

end Joint
end
end ConformalPhi4.BMS
