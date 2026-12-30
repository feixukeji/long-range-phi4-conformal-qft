import ConformalPhi4.BMS.CubicExtraction
import ConformalPhi4.BMS.CubicIntegral

/-! 将单元族的系数与 `linearPart` 中的两项对齐。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.BMS.Order.Interpolation.Cubic
open Flow Flow.FC Tiling Classical Polymer Reblock Extraction
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {D : Cov} {ε : ℝ}
  {μ : Measure Sm} {u : StepInput σ hσ}

def bg (ho : Odd L) (ε : ℝ) (D : Cov) (u : StepInput σ hσ) (φ : Field σ hσ Z) (x : Blk) :=
  if hx : up (L := L) x ∈ Z then
    Complex.exp (-potential Set.univ u.g u.m (ctAt L ε D)
      (shrinkField ho (scalingDimension ε) (X := {x})
        (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)) else 1

def insertR (ho : Odd L) (ε : ℝ) (u : StepInput σ hσ) (φ : Field σ hσ Z)
    (X : Finset Blk) (ζ : Sm) :=
  if hX : ∀ x ∈ X, up (L := L) x ∈ Z then
    u.R X (restrictSmooth σ hσ X ζ + shrinkField ho (scalingDimension ε) hX φ)
  else 0

def subtractR (L : ℕ) (ε : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (W : Finset Blk) (l : Blk) :=
  if h : l ∈ Z then localExtractR L (scalingDimension ε) W (stepRCoef L ε D μ u)
    (restrictField (singleton_subset_iff.mpr h) φ) else 0

def vacR (L : ℕ) (ε : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ) (l : Blk) :=
  ∑ W ∈ sm L l, (stepF₀ L ε D μ u W l - stepF₀ L ε D μ (bareR u) W l)

private lemma zero_read (L : ℕ) (ε : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ) (X) :
    stepRCoef L ε D μ (bareR u) X = fun _ => 0 := by
  have he (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℂ)) 0 = 0 := by
    cases j <;> simp
  simp only [stepRCoef,extractR,averagedR,bareR,integral_zero,he,remainderCoefficients,
    sub_zero,zero_div,zero_mul,mul_zero,add_zero]
  funext i
  fin_cases i <;> rfl

private lemma zero_local (L : ℕ) (ε : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (W) {l : Blk} (φ : Field σ hσ {l}) :
    localExtractR L (scalingDimension ε) W (stepRCoef L ε D μ (bareR u)) φ = 0 := by
  simp [localExtractR,zero_read,extractionPolynomial]

lemma counter_pair (φ : Field σ hσ Z) (W : Finset Blk) (l : Blk) :
    let F := fun (v : StepInput σ hσ) z => if hl : l ∈ Z then counter L ε D μ v z W
      (restrictField (singleton_subset_iff.mpr hl) φ) else 0
    Pair (F u) (F (bareR u)) 0 (subtractR L ε D μ u φ W l) := by
  intro F
  by_cases hl : l ∈ Z
  swap
  · simp only [F,dif_neg hl,subtractR]; exact Pair.const 0
  let f := subtractR L ε D μ u φ W l
  simp only [F,dif_pos hl,counter,zero_local]
  refine ⟨by fun_prop,by fun_prop,by simp,by simp,fun _ => f,differentiableAt_const _,rfl,?_⟩
  exact Eventually.of_forall fun z => by simp [f,subtractR,hl,bareR]

lemma vacuum_pair (L : ℕ) (ε : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ) (l : Blk) :
    Pair (fun z => ∑ W ∈ sm L l, vacuum L ε D μ u z W l)
      (fun z => ∑ W ∈ sm L l, vacuum L ε D μ (bareR u) z W l) 0 (vacR L ε D μ u l) := by
  unfold vacR
  refine Pair.sum0 (F := fun W z => vacuum L ε D μ u z W l)
    (G := fun W z => vacuum L ε D μ (bareR u) z W l) _ fun W _ => ?_
  refine ⟨by unfold vacuum; fun_prop,by unfold vacuum; fun_prop,by simp [vacuum],by simp [vacuum],
    fun _ => stepF₀ L ε D μ u W l - stepF₀ L ε D μ (bareR u) W l,
    differentiableAt_const _,rfl,?_⟩
  exact Eventually.of_forall fun z => by simp only [vacuum,bareR]; ring

private lemma units_eq (ho : Odd L) (hz : IsPoly L 1 Z) :
    units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
  ext x
  rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
  exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩

private lemma wt_eq (ho : Odd L) (hz : IsPoly L 1 Z) (w : Blk → ℂ) :
    Extraction.wt (blockedWeight L (kids L (nb Z)) w) Z = ∏ x ∈ kids L Z, w x := by
  have hm : ∀ x ∈ kids L Z, up (L := L) x ∈ Z := fun _ h => (mem_kids ho (i := 0) hz.2).mp h
  rw [Extraction.wt,← prod_fiberwise_of_maps_to hm]
  refine prod_congr rfl fun l hl => ?_
  unfold blockedWeight Extraction.wt
  refine prod_congr ?_ (fun _ _ => rfl)
  ext x
  rw [mem_filter,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
  exact ⟨fun h => ⟨h.2.symm ▸ hl,h.2⟩,fun h => ⟨self_nb _ h.1,h.2⟩⟩

private lemma projection (ho : Odd L) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) :
    (if Z ∈ SmA L ((kids L (nb Z)).image (up (L := L))) then
      ∑ i ∈ Z, subtractR L ε D μ u φ Z i else 0) =
    ∑ l : Z, localExtractR L (scalingDimension ε) Z (stepRCoef L ε D μ u)
      (restrictField (singleton_subset_iff.mpr l.property) φ) := by
  rw [image_kids ho (i := 0) (nb_lev hz.2)]
  split
  · rw [← sum_coe_sort Z]
    exact sum_congr rfl fun i _ => dif_pos i.property
  · rename_i h
    have hn : ¬ Z.card ≤ 8 := fun hc => h (mem_SmA.mpr ⟨self_nb _,hz.1,hc⟩)
    have he : FSp.clos L Z = ∅ := by
      refine eq_empty_of_forall_notMem fun X hx => ?_
      obtain ⟨_,_,h8,he⟩ := mem_filter.mp hx
      exact hn (he ▸ card_image_le.trans h8)
    simp [localExtractR,he]

private lemma insertion (ho : Odd L) (hz : IsPoly L 1 Z)
    (hs : SupportedOnPolymers L 0 u.R) (φ : Field σ hσ Z) (w : Blk → ℂ) :
    firstSum L (kids L (nb Z)) μ w (insertR ho ε u φ) Z =
      ∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), if he : X.image (up (L := L)) = Z then
        (∏ x ∈ kids L Z \ X, w x) * averagedR μ (restrictSmooth σ hσ X) (u.R X)
          (shrinkField ho (scalingDimension ε) (fun _ hx => he ▸ mem_image_of_mem _ hx) φ)
      else 0 := by
  let q := up (L := L)
  let S := (polys (kids L (nb Z))).filter (fun X => X.image q = Z)
  have eq : S.filter (IsPoly L 0) =
      ((kids L Z).powerset.filter (IsPoly L 0)).filter (fun X => X.image q = Z) := by
    ext X
    constructor
    · intro hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      have he := (mem_filter.mp hx).2
      have hi : X ⊆ kids L Z := fun x h => (mem_kids ho (i := 0) hz.2).mpr
        (he ▸ mem_image_of_mem _ h)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hi,hp⟩,he⟩
    · intro hx
      obtain ⟨⟨hX,hp⟩,he⟩ := (show (_ ∧ _) ∧ _ from
        ⟨mem_filter.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      have hi : X ⊆ kids L (nb Z) := fun x h => (mem_kids ho (i := 0) (nb_lev hz.2)).mpr
        (self_nb _ ((mem_kids ho (i := 0) hz.2).mp (mem_powerset.mp hX h)))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_polys.mpr ⟨hi,hp.1.1⟩,he⟩,hp⟩
  let f (X : Finset Blk) := (∫ ζ, insertR ho ε u φ X ζ ∂μ) * Extraction.wt w (kids L Z \ X)
  rw [firstSum,units_eq ho hz]
  have hsum : ∑ X ∈ S, f X = ∑ X ∈ S.filter (IsPoly L 0), f X := by
    symm
    refine sum_subset (filter_subset ..) fun X hx hn => ?_
    have hp : ¬ IsPoly L 0 X := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    simp [f,insertR,hs X hp]
  rw [hsum,eq,sum_filter]
  refine sum_congr rfl fun X _ => ?_
  by_cases he : X.image q = Z
  · have hu : ∀ x ∈ X, up (L := L) x ∈ Z := fun _ hx => he ▸ mem_image_of_mem _ hx
    rw [if_pos he,dif_pos he]
    simp only [f,insertR,dif_pos hu,averagedR,Extraction.wt]
    rw [mul_comm]
  · rw [if_neg he,dif_neg he]

theorem identify (ho : Odd L) (hz : IsPoly L 1 Z)
    (hs : SupportedOnPolymers L 0 u.R) (φ : Field σ hσ Z) :
    let Λ := kids L (nb Z)
    let w := bg ho ε D u φ
    firstSum L Λ μ w (insertR ho ε u φ) Z -
      Extraction.wt (blockedWeight L Λ w) Z *
        (if Z ∈ SmA L (Λ.image (up (L := L))) then ∑ i ∈ Z, subtractR L ε D μ u φ Z i else 0) =
      linearPart L ho ε D μ u Z φ := by
  intro Λ w
  unfold Λ
  rw [insertion ho hz hs,wt_eq ho hz,projection ho hz,linearPart]
  simp only [if_pos hz]
  rfl

end
end ConformalPhi4.BMS.Order.Interpolation.Cubic
