import ConformalPhi4.WardGasVariation

/-! In a finite gas an anchored partial perturbation is exactly affine:
the anchor can be occupied by at most one polymer. -/
open Finset
namespace ConformalPhi4.BMS.BulkGas
noncomputable section
open Polymer Cluster Extraction Ins Classical
set_option maxHeartbeats 1200000
variable {ι α : Type} {T : ι → ι → Prop} {Λ : Finset ι} {y : ι}
variable (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
  (hy : y ∈ Λ) (v dv : ι → ℂ) (K dK : Finset ι → ℂ)

def around (T : ι → ι → Prop) (Λ : Finset ι) (K : Finset ι → ℂ) (y : ι)
    (X : Finset ι) :=
  ∑ S ∈ (fat T Λ {y}).filter (fun S => {y} ∪ U S = X),
    if y ∈ U S then 0 else ∏ Z ∈ S, K Z

def allot (dK : Finset ι → ℂ) (y : ι) (X : Finset ι) :=
  if y ∈ X then ((X.card:ℝ)⁻¹:ℝ) • dK X else 0

def cellPath (v dv : ι → ℂ) (y : ι) (t : ℂ) (i : ι) :=
  v i + t * (if i = y then dv i else 0)

def packPath (K dK : Finset ι → ℂ) (y : ι) (t : ℂ) :=
  K + t • allot dK y

def mark (T : ι → ι → Prop) (Λ : Finset ι) (dv : ι → ℂ) (K dK : Finset ι → ℂ)
    (y : ι) (X : Finset ι) := dv y * around T Λ K y X + allot dK y X

lemma cell_diff (t : ℂ) (X : Finset ι) :
    unitA T Λ (cellPath v dv y t) K {y} X - unitA T Λ v K {y} X =
      t * (dv y * around T Λ K y X) := by
  rw [unitA,unitA,← sum_sub_distrib,around,mul_sum,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : y ∈ U S
  · have he : ({y} : Finset ι) \ U S = ∅ := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr h)
    rw [he,prod_empty,prod_empty,if_pos h,mul_zero,mul_zero,sub_self]
  have he : ({y} : Finset ι) \ U S = {y} := by ext; simp; aesop
  rw [he,prod_singleton,prod_singleton,cellPath,if_pos rfl,if_neg h]
  ring

include hr in
lemma complement_same (t : ℂ) {X : Finset ι} (hx : y ∈ X) :
    gOut T Λ (cellPath v dv y t) K X = gOut T Λ v K X :=
  gOut_congr hr (fun i _ hi => by simp [cellPath,show i ≠ y by rintro rfl; contradiction])
    (fun _ _ _ => rfl)

include hr hs hy in
lemma cell_gas (t : ℂ) :
    gasOn T Λ (cellPath v dv y t) K - gasOn T Λ v K =
      t * insertOne T Λ v K (fun X => dv y * around T Λ K y X) := by
  have h := singleton_subset_iff.mpr hy
  rw [gas_unit hr hs h,gas_unit hr hs h,insertOne,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_assoc,← cell_diff]
  by_cases hx : y ∈ X
  · rw [complement_same hr _ _ _ _ hx,sub_mul]
  have hz (u : ι → ℂ) : unitA T Λ u K {y} X = 0 :=
    by_contra fun h => hx (Fill.unit_contains h (mem_singleton_self _))
  simp [hz]

include hr hs hy in
theorem affine (t : ℂ) :
    gasOn T Λ (cellPath v dv y t) (packPath K dK y t) =
      gasOn T Λ v K + t * insertOne T Λ v K (mark T Λ dv K dK y) := by
  have ha : Volume.At y (t • allot dK y) := by
    intro X hx; simp [allot,hx]
  have h : insertOne T Λ (cellPath v dv y t) K (t • allot dK y) =
      t * insertOne T Λ v K (allot dK y) := by
    rw [insertOne,insertOne,mul_sum]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : y ∈ X
    · rw [complement_same hr v dv K t hx,Pi.smul_apply,smul_eq_mul,mul_assoc]
    simp [allot,hx]
  rw [packPath,Volume.gas_add hr hs _ _ _ ha,h,
    sub_eq_iff_eq_add'.mp (cell_gas hr hs hy v dv K t)]
  simp only [insertOne,mark,add_mul,sum_add_distrib,mul_add,add_assoc]

end
end ConformalPhi4.BMS.BulkGas
