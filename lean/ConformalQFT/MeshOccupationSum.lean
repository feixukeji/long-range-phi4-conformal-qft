import ConformalQFT.MeshOccupation

/-! Sum the field jets of the families with a fixed coarse support, then
apply the rooted polymer estimate. The individual terms are arbitrary
functions subject to the supplied family bounds. -/

namespace ConformalQFT.Lattice.Mesh.Occupation
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Polymer Reblock Extraction Cluster ActBound Joint
open BMS.Order.Fluct BMS.Order.Interpolation
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform

attribute [local irreducible] Dg

private lemma sum_to_output {σ n L : ℕ} {hσ : 2 ≤ σ} {r κ : ℝ} {star : Bool}
    {Z : Finset Blk} (f : Finset Label → BMS.Field σ hσ Z → ℂ)
    {k : Finset Blk → ℝ} {d : ℝ} (hk : ∀ X, 0 ≤ k X) (hd : 0 ≤ d)
    (ht : ∀ S ∈ BMS.Order.Fluct.index L Z,
      ContDiff ℝ n (f S) ∧ ∀ φ, BMS.Order.fieldJet n r (f S) (evalAt star φ) ≤ (n+1:ℝ≥0∞) *
        ENNReal.ofReal ((2:ℝ)^Z.card * (if Ok (Tch L) S then ∏ i ∈ S, Joint.weight k d i else 0)) *
          ENNReal.ofReal (target star κ φ)) :
    output star n r κ (fun φ => ∑ S ∈ BMS.Order.Fluct.index L Z, f S φ) ≤
      (n+1:ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^Z.card * Joint.majorant L (nb Z) k d Z) := by
  let a := (n+1:ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^Z.card * Joint.majorant L (nb Z) k d Z)
  have hj (φ : BMS.Field σ hσ Z) :
      BMS.Order.fieldJet n r (fun ψ => ∑ S ∈ BMS.Order.Fluct.index L Z, f S ψ) (evalAt star φ) ≤
        a * ENNReal.ofReal (target star κ φ) := by
    refine (jet_sum _ f (fun S hS => (ht S hS).1) r _).trans ?_
    unfold a Joint.majorant nact Extraction.act
    rw [mul_sum, ENNReal.ofReal_sum_of_nonneg, mul_sum, sum_mul]
    · exact sum_le_sum fun S hS => (ht S hS).2 φ
    · intro S _
      refine mul_nonneg (by positivity) ?_
      split
      · exact prod_nonneg fun i _ => Joint.cost_real hk hd i
      · exact le_rfl
  cases star
  · exact iSup_le fun φ => (ENNReal.div_le_iff
      (ENNReal.ofReal_pos.mpr (show 0 < largeReg κ φ from Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top).mpr (hj φ)
  · simpa only [evalAt, target, if_true, ENNReal.ofReal_one, mul_one] using! hj 0

theorem global_sum {σ n L : ℕ} {hσ : 2 ≤ σ} {p h r κ α : ℝ} {star : Bool}
    (ho : Odd L) (hl : 180 ≤ L) (hp : BMS.Order.Fluct.buffer p ^ 9 ≤ (L:ℝ))
    (U : ∀ X, BMS.Order.DoubleActivity n σ hσ X) (V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l})
    (H : Admissible L h κ α U V) (f : ∀ Z : Finset Blk, Finset Label → BMS.Field σ hσ Z → ℂ)
    (ht : ∀ Z : Finset Blk, IsPoly L 1 Z → ∀ S ∈ BMS.Order.Fluct.index L Z,
      (∀ i, bound star r κ α U V i ≠ ⊤) →
      let k := fun X => (kSize star r κ α U X).toReal
      let d := (pSize star r κ α V).toReal
      ContDiff ℝ n (f Z S) ∧ ∀ φ, BMS.Order.fieldJet n r (f Z S) (evalAt star φ) ≤ (n+1:ℝ≥0∞) *
        ENNReal.ofReal ((2:ℝ)^Z.card * (if Ok (Tch L) S then ∏ i ∈ S, Joint.weight k d i else 0)) *
          ENNReal.ofReal (target star κ φ))
    (hs : total star L r κ α U V ≤ ENNReal.ofReal ((Dg L:ℝ) * BMS.Order.Fluct.fee L p)⁻¹) :
    polymerNorm L 1 p (fun Z => output star n r κ (fun φ => if IsPoly L 1 Z then
      ∑ S ∈ BMS.Order.Fluct.index L Z, f Z S φ else 0)) ≤
      ENNReal.ofReal (((n:ℝ)+1) * BMS.Order.Fluct.fee L p) * total star L r κ α U V := by
  let N := kSize star r κ α U
  let β := (polymerNorm L 0 0 N).toReal
  let d := (pSize star r κ α V).toReal
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  obtain ⟨hK, hP⟩ := ENNReal.add_ne_top.mp hfin
  have hb (i : Label) : bound star r κ α U V i ≠ ⊤ := by
    cases i with
    | inl X =>
      by_cases hx : IsPoly L 0 X
      · exact ne_top_of_le_ne_top hK (le_polymerNorm ho.pos le_rfl hx N)
      · exact (H.zero star r X hx).trans_ne ENNReal.zero_ne_top
    | inr _ => exact hP
  have hn : polymerNorm L 0 0 N = ENNReal.ofReal β := (ENNReal.ofReal_toReal hK).symm
  have he : total star L r κ α U V = ENNReal.ofReal (β+d) := by
    rw [total, ENNReal.ofReal_add hβ hd, ← hn, show ENNReal.ofReal d = _ from ENNReal.ofReal_toReal hP]
  have hfee := BMS.Order.Fluct.fee_pos ho p
  have hcost := mul_pos (zero_lt_one.trans_le (one_le_Dg (L := L))) hfee
  have hsmall : (Dg L:ℝ) * (BMS.Order.Fluct.fee L p * (β+d)) ≤ 1 := by
    have hu := (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr hcost).le).mp (he.symm.le.trans hs)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu hcost.le).trans_eq (mul_inv_cancel₀ hcost.ne')
  refine (BMS.Order.Fluct.global_sum (a := (n+1:ℝ≥0∞)) ho hl hp hd hβ
    (H.zero star r) hn.le hsmall ?_).trans_eq ?_
  · intro Z hz
    simp only [if_pos hz]
    exact sum_to_output (f Z) (fun _ => ENNReal.toReal_nonneg) hd (fun S hS => ht Z hz S hS hb)
  · rw [he, ENNReal.ofReal_mul hfee.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

end ConformalQFT.Lattice.Mesh.Occupation
