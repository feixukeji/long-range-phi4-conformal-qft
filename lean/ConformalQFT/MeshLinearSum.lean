import ConformalQFT.MeshProjection
import ConformalPhi4.BMS.LinearSum

/-! Reindex the part linear in the remainder by fine polymers.
Each small polymer pays for the entire six-term polynomial before
projection to its coarse support. -/
namespace ConformalQFT.Lattice.Mesh.Linear
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Linear
open private BMS.Order.Linear.filter_small from ConformalPhi4.BMS.LinearSum
open private point_shrink from ConformalQFT.MeshShrink
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

variable {σ M L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}

def fragment (M L : ℕ) (d : ℝ) (a : Fin 6 → ℂ) (φ : BMS.Field σ hσ Z) (l : Z) (x : Blk) :=
  (∑ z ∈ sites M x.pos, extractionValue M L d a
    (restrictField (singleton_subset_iff.mpr l.property) φ) z) / (M:ℂ)^3

lemma fragment_eq (ho : Odd L) (hM : Odd M) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (d : ℝ) (a : Fin 6 → ℂ) (φ : BMS.Field σ hσ Z) :
    (∑ l : Z, ∑ x ∈ X.filter (fun x => up (L := L) x = l.val), fragment M L d a φ l x) =
      meshPoly M a (shrinkField ho d hu φ) := by
  have h (l : Z) :
      (∑ x ∈ X.filter (fun x => up (L := L) x = l.val), fragment M L d a φ l x) =
      ∑ x : X, if up (L := L) x.val = l.val then fragment M L d a φ l x.val else 0 := by
    rw [sum_filter,← sum_coe_sort X]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let l : Z := ⟨_,hu _ x.property⟩
  rw [sum_eq_single_of_mem l (mem_univ _)]
  · rw [if_pos (show up (L := L) x.val = l.val from rfl),fragment]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    have hy := cb_sub_cube (point_in_cb hM x.val hz)
    have hy' : (L:ℝ)⁻¹ • (point M z).ofLp ∈ Flow.FC.cube l.val.pos :=
      shrink_cube ho x.val ⟨_,hy,rfl⟩
    have htr (i) := trace_restrictField (singleton_subset_iff.mpr l.property) φ
      ⟨l.val,mem_singleton_self _⟩ i hy'
    simp only [cell,extractionValue,point_shrink,blockValue,blockPartial,htr,
      trace_shrinkField ho hu d φ x _ hy,show order (zeroIndex 2).val = 0 from rfl,
      Nat.cast_zero,sub_zero,Spatial.order_one,Nat.cast_one]
    rfl
  · intro y _ hn
    exact if_neg (fun he => hn (Subtype.ext he.symm))

def projected (M : ℕ) (ho : Odd L) (d : ℝ) (a : Coefficients) (X : Finset Blk)
    (φ : BMS.Field σ hσ Z) :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then meshPoly M (a X) (shrinkField ho d hu φ) else 0

lemma polynomial_sum (ho : Odd L) (hM : Odd M) (d : ℝ) (a : Coefficients)
    (φ : BMS.Field σ hσ Z) :
    (∑ l : Z, meshExtractR M L d Z a (restrictField (singleton_subset_iff.mpr l.property) φ)) =
      ∑ X ∈ fibre L Z, if X.card ≤ 8 then projected M ho d a X φ else 0 := by
  rw [← sum_filter,← BMS.Order.Linear.filter_small]
  unfold meshExtractR
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [BMS.Order.Linear.filter_small] at hx
  have hu := into (mem_filter.mp hx).1
  rw [projected,dif_pos hu]
  exact Linear.fragment_eq ho hM hu d (a X) φ

def localTerm (M : ℕ) (b : ℝ) (P : Measure Sm) (u : Input σ hσ)
    (X : Finset Blk) : BMS.Field σ hσ X → ℂ :=
  if X.card ≤ 8 then adjustedR M P u.g u.m b (u.R X) else mean P (u.R X)

def branch (M : ℕ) (ho : Odd L) (ε c : ℝ) (P : Measure Sm) (u : Input σ hσ)
    (Z X : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  let d := scalingDimension ε
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
    localTerm M ((L:ℝ)^(-(2*d))*c) P u X (shrinkField ho d hu φ) *
      Occupation.unused M L ε u.g u.m c X φ
  else 0

theorem assemble (ho : Odd L) (hM : Odd M) (hz : IsPoly L 1 Z)
    (ε c : ℝ) (P : Measure Sm) (u : Input σ hσ) :
    meshLinear M ho ε ((L:ℝ)^(-(2*scalingDimension ε))*c) P u Z =
      fun φ => ∑ X ∈ fibre L Z, branch M ho ε c P u Z X φ := by
  funext φ
  let d := scalingDimension ε
  let b := (L:ℝ)^(-(2*d))*c
  let a := probes u P b
  let w := Step.omitted M ho d u.g u.m b φ
  have hw (X) (hx : X ⊆ kids L Z) : (∏ x ∈ kids L Z \ X, w x) =
      Occupation.unused M L ε u.g u.m c X φ :=
    Step.weight_uncovered ho hM d u.g u.m c φ hz.2 hx
  let raw := fun X : Finset Blk => if he : X.image (up (L := L)) = Z then
    (∏ x ∈ kids L Z \ X, w x) * mean P (u.R X)
      (shrinkField ho d (fun x hx => he ▸ mem_image_of_mem _ hx) φ) else 0
  have hsum : (∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), raw X) =
      ∑ X ∈ fibre L Z, raw X := by
    unfold fibre
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : X.image (up (L := L)) = Z <;> simp [raw,hx]
  rw [meshLinear,if_pos hz]
  change (∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), raw X) -
    (∏ x ∈ kids L Z, w x) * (∑ l : Z, meshExtractR M L d Z a
      (restrictField (singleton_subset_iff.mpr l.property) φ)) = _
  rw [hsum,Linear.polynomial_sum ho hM,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun X hx => ?_
  have hu := into hx
  have hx' := mem_powerset.mp (mem_filter.mp (mem_filter.mp hx).1).1
  unfold raw
  rw [dif_pos (info hx).2,branch,dif_pos hu,localTerm]
  by_cases h8 : X.card ≤ 8
  · have hjoin : Complex.exp (-meshPotential M ∅ u.g u.m b (shrinkField ho d hu φ)) *
        Occupation.unused M L ε u.g u.m c X φ = ∏ x ∈ kids L Z, w x := by
      rw [← hw X hx',Step.weight_subset ho hM d u.g u.m b φ hu]
      change (∏ x ∈ X, w x) * (∏ x ∈ kids L Z \ X, w x) = _
      rw [← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hx']
    rw [if_pos h8,if_pos h8,projected,dif_pos hu,adjustedR,sub_mul,mul_assoc,hw X hx',hjoin]
    exact congrArg₂ (· - ·) (mul_comm ..) (mul_comm ..)
  · rw [if_neg h8,if_neg h8,mul_zero,sub_zero,hw X hx',mul_comm]

end
end ConformalQFT.Lattice.Mesh.Linear
