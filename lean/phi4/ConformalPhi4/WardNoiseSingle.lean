import ConformalPhi4.WardNoiseStretch
import ConformalPhi4.WardWickBare

/-! The only surviving label for a pure one-cell mark at zero background. -/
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
local notation "parentY" => up (L := L) y
variable (hy₀ : y.lev = 0)
  (hoff : ∀ X, X ≠ {y} → (w X).toFun = fun _ => 0)
  (hat : ∀ φ, w {y} φ = Complex.exp (-potential Set.univ u.g u.m ((D.C : E3 → ℝ) 0) φ))
  (hmean : ∫ ζ, (r ζ:ℂ) ∂M.P = 0)

def isolated (y : Blk) : Finset Label := {Sum.inl {y}}

lemma isolated_cover (L : ℕ) (y : Blk) :
    supp (cl (up (L := L))) (isolated y) = {up (L := L) y} := by
  rw [isolated,supp,singleton_biUnion]
  exact image_singleton (up (L := L)) y

include hz hoff in
lemma other_zero (ho : Odd L) (K : ∀ X, Activity σ hσ X) (r : Sm → ℝ)
    (hC : S ∈ connected L Z) (hn : S ≠ isolated y) (φ : Field σ hσ Z) :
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
  by_cases hl : ∃ X ∈ S.toLeft, X ≠ {y}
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
  have hs : ∀ a ∈ S, a = Sum.inl {y} := by
    rintro (X|x) hx
    · exact congrArg Sum.inl (hl X (mem_toLeft.mpr hx))
    · exact False.elim (hr ⟨_,mem_toRight.mpr hx⟩)
  obtain ⟨a,ha⟩ := (mem_filter.mp (mem_filter.mp hC).1).2.1
  exact eq_singleton_iff_unique_mem.mpr ⟨hs a ha ▸ ha,hs⟩

include hz hoff in
lemma naked_off (ho : Odd L) (K : ∀ X, Activity σ hσ X) (r : Sm → ℝ)
    (hn : Z ≠ {parentY}) :
    naked ho e D.cov M.P u K w r Z = fun _ => 0 := by
  funext φ
  refine sum_eq_zero fun S hS => other_zero hz hoff ho K r hS ?_ φ
  rintro rfl
  exact hn ((mem_filter.mp hS).2.symm.trans (isolated_cover L y))

include hy₀ hoff in
theorem naked_at (ho : Odd L) (K : ∀ X, Activity σ hσ X) (r : Sm → ℝ) :
    naked ho e D.cov M.P u K w r {parentY} = fun φ =>
      average M.P r (fun ζ ψ => w {y} (ζ + ψ))
        (shrinkField ho (scalingDimension e) (Wick.up_single L y) φ) *
        uncovered L e D.cov u.g u.m {y} φ := by
  let Z := ({parentY} : Finset Blk)
  have hz : IsPoly L 1 Z := Wick.single_poly L (by simp [up,hy₀])
  have hs := isolated_cover L y
  have hm : ({y} : Finset Blk) ∈ polys (kids L (nb Z)) := by
    refine mem_polys.mpr ⟨singleton_subset_iff.mpr ?_,singleton_nonempty _⟩
    exact (mem_kids ho (i := 0) (nb_lev hz.2)).mpr (self_nb _ (mem_singleton_self _))
  have hC : isolated y ∈ connected L Z := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr (inl_mem_disjSum.mpr hm)),
      Step.conn_singleton _ _⟩,hs⟩
  have hl : (isolated y).toLeft = {{y}} := by ext; simp [isolated]
  have hr : (isolated y).toRight = ∅ := by ext; simp [isolated]
  have hS : Ok (Tch L) (isolated y) := by
    rw [Ok,hr,hl]
    exact ⟨fun _ h _ h' hn => False.elim
      (hn ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)),disjoint_empty_left _⟩
  have hu : occ (isolated y) = {y} := by rw [occ,hl,hr,union_empty,U,singleton_biUnion]; rfl
  have hv : units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
    ext x
    rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
    exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩
  have hh : ({y} : Finset Blk) ⊆ kids L Z :=
    singleton_subset_iff.mpr ((mem_kids ho (i := 0) hz.2).mpr (mem_singleton_self _))
  funext φ
  rw [naked,stretched,fluct,sum_eq_single_of_mem _ hC
    (fun _ h hn => other_zero hz hoff ho K r h hn _),weightedTerm,dif_pos hz]
  dsimp only
  rw [wgt,if_pos hS,hu,hl,hr,hs,prod_empty,prod_singleton,mul_one,hv,Extraction.wt,
    uncovered_eq ho e D.cov _ _ hz.2 hh]
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  dsimp only
  rw [readSub,dif_pos hh,map_add,restrictField_restrictSmooth,restrict_shrink]
  simp only [paint,Activity.add,Activity.smul,zero_smul,one_smul,zero_add]

end
end ConformalPhi4.BMS.Joint
