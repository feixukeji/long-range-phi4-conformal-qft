import ConformalPhi4.WardInitialRegion
import ConformalPhi4.WardNoiseSingle

/-! The isolated term on a whole finite region. Only the cover
of the region has a nonzero coefficient. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
open Volume (cover)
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

variable (hY : IsPoly L 0 Y) (hoff : ∀ X, X ≠ Y → (w X).toFun = fun _ => 0)

def alone (Y : Finset Blk) : Finset Label := {Sum.inl Y}

lemma alone_cover (L : ℕ) (Y : Finset Blk) :
    supp (cl (up (L := L))) (alone Y) = cover L Y := by
  rw [alone,supp,singleton_biUnion]; rfl

include hz hoff in
lemma else_zero (ho : Odd L) (K : ∀ X, Activity σ hσ X) (r : Sm → ℝ)
    (hC : S ∈ connected L Z) (hn : S ≠ alone Y) (φ : Field σ hσ Z) :
    weightedTerm ho e D.cov M.P u (paint K w 0 1) r Z 0 S φ = 0 := by
  rw [weightedTerm,dif_pos hz]
  dsimp only
  unfold wgt
  split_ifs with h
  swap
  · rfl
  by_cases hr : S.toRight.Nonempty
  · obtain ⟨i,hi⟩ := hr
    rw [prod_eq_zero hi (funext fun ζ => zero_mul _),mul_zero]
    simp
  by_cases hl : ∃ X ∈ S.toLeft, X ≠ Y
  · obtain ⟨X,hX,hx⟩ := hl
    have he (ψ : Field σ hσ (kids L Z)) : readSub (paint K w 0 1) X ψ = 0 := by
      unfold readSub
      split
      · simp [paint,Activity.add,Activity.smul,hoff _ hx]
      · rfl
    rw [prod_eq_zero hX (funext fun (ζ : Sm) => he (restrictSmooth σ hσ _ ζ + shrinkField ho (scalingDimension e) (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ)),zero_mul]
    simp
  push Not at hl
  exfalso
  apply hn
  have hs : ∀ a ∈ S, a = Sum.inl Y := by
    rintro (X|x) hx
    · exact congrArg Sum.inl (hl X (mem_toLeft.mpr hx))
    · exact False.elim (hr ⟨_,mem_toRight.mpr hx⟩)
  obtain ⟨a,ha⟩ := (mem_filter.mp (mem_filter.mp hC).1).2.1
  exact eq_singleton_iff_unique_mem.mpr ⟨hs a ha ▸ ha,hs⟩

include hz hoff in
lemma naked_region_off (ho : Odd L) (K : ∀ X, Activity σ hσ X) (r : Sm → ℝ)
    (hn : Z ≠ (cover L Y)) :
    naked ho e D.cov M.P u K w r Z = fun _ => 0 := by
  funext φ
  refine sum_eq_zero fun S hS => else_zero hz hoff ho K r hS ?_ φ
  rintro rfl
  exact hn ((mem_filter.mp hS).2.symm.trans (alone_cover L Y))

include hY hoff in
theorem naked_region_at (ho : Odd L) (K : ∀ X, Activity σ hσ X) (r : Sm → ℝ) :
    naked ho e D.cov M.P u K w r (cover L Y) = fun φ =>
      average M.P r (fun ζ ψ => w Y (ζ + ψ))
        (shrinkField ho (scalingDimension e) (show ∀ x ∈ Y, up (L := L) x ∈ cover L Y from fun x hx => mem_image_of_mem _ hx) φ) *
        uncovered L e D.cov u.g u.m Y φ := by
  let Z := ((cover L Y) : Finset Blk)
  have hz : IsPoly L 1 Z := DCutoff.Dynamics.Initial.cover_poly ho hY
  have hs := alone_cover L Y
  have hm : (Y : Finset Blk) ∈ polys (kids L (nb Z)) := by
    refine mem_polys.mpr ⟨?_,hY.1.1⟩
    intro x hx
    exact (mem_kids ho (i := 0) (nb_lev hz.2)).mpr (self_nb _ (mem_image_of_mem _ hx))
  have hC : alone Y ∈ connected L Z := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr (inl_mem_disjSum.mpr hm)),
      Step.conn_singleton _ _⟩,hs⟩
  have hl : (alone Y).toLeft = {Y} := by ext; simp [alone]
  have hr : (alone Y).toRight = ∅ := by ext; simp [alone]
  have hS : Ok (Tch L) (alone Y) := by
    rw [Ok,hr,hl]
    exact ⟨fun _ h _ h' hn => False.elim
      (hn ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)),disjoint_empty_left _⟩
  have hu : occ (alone Y) = Y := by rw [occ,hl,hr,union_empty,U,singleton_biUnion]; rfl
  have hv : units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
    ext x
    rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
    exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩
  have hh : (Y : Finset Blk) ⊆ kids L Z :=
    fun _ hx => (mem_kids ho (i := 0) hz.2).mpr (mem_image_of_mem _ hx)
  funext φ
  rw [naked,stretched,fluct,sum_eq_single_of_mem _ hC
    (fun _ h hn => else_zero hz hoff ho K r h hn _),weightedTerm,dif_pos hz]
  dsimp only
  rw [wgt,if_pos hS,hu,hl,hr,hs,prod_empty,prod_singleton,mul_one,hv,Extraction.wt,
    uncovered_eq ho e D.cov _ _ hz.2 hh]
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  dsimp only
  rw [readSub,dif_pos hh,map_add,restrictField_restrictSmooth,restrict_shrink]
  simp only [paint,Activity.add,Activity.smul,zero_smul,one_smul,zero_add]

end
end ConformalPhi4.BMS.Joint
