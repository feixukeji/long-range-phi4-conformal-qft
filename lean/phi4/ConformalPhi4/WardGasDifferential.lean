import ConformalPhi4.WardGasPartial

/-! Summing the block variations gives the first derivative of the
actual finite polynomial gas, evaluated on arbitrary background fields. -/
open Finset
namespace ConformalPhi4.BMS.BulkGas
noncomputable section
open Polymer Cluster Extraction Ins Classical
set_option maxHeartbeats 1200000
variable {ι α : Type} {T : ι → ι → Prop} {Λ : Finset ι} {y : ι}
variable (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
  (hy : y ∈ Λ) (v dv : ι → ℂ) (K dK : Finset ι → ℂ)

lemma split_cell {u : ℂ → ι → ℂ} {i : ι} (hi : i ∈ Λ)
    (h : HasDerivAt (fun t => u t i) (dv i) 0) :
    Splits Λ (fun t => u t i) (fun y t => cellPath (u 0) dv y t i) := by
  refine ⟨fun y => if i = y then dv i else 0,?_,fun y _ => ?_⟩
  · simpa [hi] using h
  refine ⟨by simp [cellPath],?_⟩
  simpa [cellPath] using! (((hasDerivAt_id' (0:ℂ)).mul_const
    (if i = y then dv i else 0)).const_add (u 0 i))

lemma allot_sum {Y : Finset ι} (hy : Y ⊆ Λ) (hne : Y.Nonempty) :
    ∑ y ∈ Λ, allot dK y Y = dK Y := by
  have hp : (Y.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  rw [← sum_subset hy (f := fun y => allot dK y Y) (fun i _ hi => if_neg hi)]
  rw [sum_congr (f := fun y => allot dK y Y) (rfl : Y = Y) (g := fun _ => (Y.card:ℝ)⁻¹ • dK Y) (fun _ hi => if_pos hi),
    sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hp]

lemma split_pack {p : ℂ → Finset ι → ℂ} {Y : Finset ι} (hy : Y ⊆ Λ)
    (hne : Y.Nonempty) (h : HasDerivAt (fun t => p t Y) (dK Y) 0) :
    Splits Λ (fun t => p t Y) (fun y t => packPath (p 0) dK y t Y) := by
  refine ⟨fun y => allot dK y Y,?_,fun y _ => ?_⟩
  · rw [allot_sum dK hy hne]; exact h
  refine ⟨by simp [packPath],?_⟩
  simpa [packPath] using! (((hasDerivAt_id' (0:ℂ)).mul_const (allot dK y Y)).const_add (p 0 Y))

include hr hs in
theorem derivative (u : ℂ → ι → ℂ) (p : ℂ → Finset ι → ℂ)
    (hu : ∀ i ∈ Λ, HasDerivAt (fun t => u t i) (dv i) 0)
    (hp : ∀ Y ⊆ Λ, Y.Nonempty → HasDerivAt (fun t => p t Y) (dK Y) 0) :
    HasDerivAt (fun t => gasOn T Λ (u t) (p t))
      (∑ i ∈ Λ, insertOne T Λ (u 0) (p 0) (mark T Λ dv (p 0) dK i)) 0 := by
  have h := Splits.gas (T := T) (u := u) (K := p) (Λ := Λ)
    (v := cellPath (u 0) dv) (k := packPath (p 0) dK)
    (fun i hi => split_cell dv hi (hu i hi)) (fun Y hy hne => split_pack dK hy hne (hp Y hy hne))
  refine h.combine _ fun i hi => ?_
  simp_rw [affine hr hs hi]
  let d := insertOne T Λ (u 0) (p 0) (mark T Λ dv (p 0) dK i)
  simpa using! (((hasDerivAt_id' (0:ℂ)).mul_const d).const_add (gasOn T Λ (u 0) (p 0)))

end
end ConformalPhi4.BMS.BulkGas
