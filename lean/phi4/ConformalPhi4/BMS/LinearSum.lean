import ConformalPhi4.BMS.LinearFine

/-! 把按粗块分配的抽取多项式按原细聚合物重排，并把完整粗权拆为
未覆盖区的粗权与被覆盖细聚合物的权。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical Spatial
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z X : Finset Blk}

def fibre (L : ℕ) (Z : Finset Blk) :=
  ((kids L Z).powerset.filter (IsPoly L 0)).filter fun X => X.image (up (L := L)) = Z

lemma info (h : X ∈ fibre L Z) : IsPoly L 0 X ∧ X.image (up (L := L)) = Z :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

lemma into (h : X ∈ fibre L Z) (x) (hx : x ∈ X) : up (L := L) x ∈ Z :=
  (info h).2 ▸ mem_image_of_mem _ hx

private lemma filter_small : FSp.clos L Z = (fibre L Z).filter fun X => X.card ≤ 8 := by
  ext X
  simp only [FSp.clos,fibre,mem_filter]
  tauto

private def fragment (L : ℕ) (d : ℝ) (a : Fin 6 → ℂ) (φ : Field σ hσ Z) (l : Z) (x : Blk) :=
  let f := restrictField (singleton_subset_iff.mpr l.property) φ
  ∫ y in cb x, extractionPolynomial a
    ((L:ℝ)^(-d) * blockValue f ((L:ℝ)⁻¹ • y))
    (fun i => (L:ℝ)^(-d-1) * blockPartial f i ((L:ℝ)⁻¹ • y))

lemma fragment_eq (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (d : ℝ) (a : Fin 6 → ℂ) (φ : Field σ hσ Z) :
    (∑ l : Z, ∑ x ∈ X.filter (fun x => up (L := L) x = l.val), fragment L d a φ l x) =
      poly a (shrinkField ho d hu φ) := by
  have h (l : Z) :
      (∑ x ∈ X.filter (fun x => up (L := L) x = l.val), fragment L d a φ l x) =
      ∑ x : X, if up (L := L) x.val = l.val then fragment L d a φ l x.val else 0 := by
    rw [sum_filter,← sum_coe_sort X]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let z : Z := ⟨_,hu _ x.property⟩
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · rw [if_pos (by rfl : up (L := L) x.val = z.val)]
    unfold fragment
    refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    have hy' : (L:ℝ)⁻¹ • y ∈ cube z.val.pos := shrink_cube ho x.val ⟨_,cb_sub_cube hy,rfl⟩
    have htr (i) := trace_restrictField (singleton_subset_iff.mpr z.property) φ
      ⟨z.val,mem_singleton_self _⟩ i hy'
    simp only [cell,blockValue,blockPartial,htr,trace_shrinkField ho hu d φ x _ (cb_sub_cube hy),
      show order (zeroIndex 2).val = 0 from rfl,Nat.cast_zero,sub_zero,order_one,Nat.cast_one]
    rfl
  · intro l _ hn
    exact if_neg (fun he => hn (Subtype.ext he.symm))

def projected (ho : Odd L) (d : ℝ) (a : Finset Blk → Fin 6 → ℂ)
    (X : Finset Blk) (φ : Field σ hσ Z) :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then poly (a X) (shrinkField ho d hu φ) else 0

lemma polynomial_sum (ho : Odd L) (d : ℝ) (a : Finset Blk → Fin 6 → ℂ)
    (φ : Field σ hσ Z) :
    (∑ l : Z, localExtractR L d Z a (restrictField (singleton_subset_iff.mpr l.property) φ)) =
      ∑ X ∈ fibre L Z, if X.card ≤ 8 then projected ho d a X φ else 0 := by
  rw [← sum_filter,← filter_small]
  unfold localExtractR
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [filter_small] at hx
  have hu := into (mem_filter.mp hx).1
  rw [projected,dif_pos hu]
  exact fragment_eq ho hu d (a X) φ

def localTerm (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (X : Finset Blk) : Field σ hσ X → ℂ :=
  if X.card ≤ 8 then adjusted L ε D P u X else mean P (u.R X)

def term (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (Z X : Finset Blk) (φ : Field σ hσ Z) :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
    localTerm L ε D P u X (shrinkField ho (scalingDimension ε) hu φ) *
      uncovered L ε D u.g u.m X φ
  else 0

lemma assemble (ho : Odd L) (hz : IsPoly L 1 Z)
    (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ) :
    linearPart L ho ε D P u Z = fun φ => ∑ X ∈ fibre L Z, term ho ε D P u Z X φ := by
  funext φ
  let d := scalingDimension ε
  let ct := ctAt L ε D
  let a := stepRCoef L ε D P u
  let w := fun x : Blk => if hx : up (L := L) x ∈ Z then
    Complex.exp (-potential Set.univ u.g u.m ct (shrinkField ho d (X := {x})
      (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)) else 1
  have hw (X) (hx : X ⊆ kids L Z) : (∏ x ∈ kids L Z \ X, w x) =
      uncovered L ε D u.g u.m X φ := by
    rw [← uncovered_eq ho ε D u.g u.m hz.2 hx]
    refine prod_congr rfl fun x hi => ?_
    have hy := (mem_sdiff.mp hi).1
    rw [show w x = _ from dif_pos ((mem_kids ho (i := 0) hz.2).mp hy),singleWeight,dif_pos hy]
    rfl
  have hfull : (∏ x ∈ kids L Z, w x) = Complex.exp (-Projection.coarse L ε D u.g u.m φ) := by
    have h := hw ∅ (empty_subset _)
    simp only [Finset.sdiff_empty,uncovered,show scaledRegion L ∅ = ∅ by simp [scaledRegion],
      Set.sdiff_empty,potential_full] at h
    exact h
  let raw := fun X : Finset Blk => if he : X.image (up (L := L)) = Z then
    (∏ x ∈ kids L Z \ X, w x) * mean P (u.R X)
      (shrinkField ho d (fun x hx => he ▸ mem_image_of_mem _ hx) φ) else 0
  have hsum : (∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), raw X) =
      ∑ X ∈ fibre L Z, raw X := by
    unfold fibre
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : X.image (up (L := L)) = Z <;> simp [raw,hx]
  unfold linearPart
  simp only [if_pos hz]
  change (∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), raw X) -
    (∏ x ∈ kids L Z, w x) * (∑ l : Z, localExtractR L d Z a
      (restrictField (singleton_subset_iff.mpr l.property) φ)) = _
  rw [hsum,hfull,polynomial_sum ho,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun X hx => ?_
  have hu := into hx
  unfold raw
  rw [dif_pos (info hx).2,hw X (mem_powerset.mp (mem_filter.mp (mem_filter.mp hx).1).1),
    term,dif_pos hu,localTerm]
  by_cases h8 : X.card ≤ 8
  · rw [if_pos h8,if_pos h8,projected,dif_pos hu,adjusted,sub_mul,mul_assoc,
      Projection.tilde_join ho hz hu]
    exact congrArg₂ (· - ·) (mul_comm ..) (mul_comm ..)
  · rw [if_neg h8,if_neg h8,mul_zero,sub_zero,mul_comm]

end
end ConformalPhi4.BMS.Order.Linear
