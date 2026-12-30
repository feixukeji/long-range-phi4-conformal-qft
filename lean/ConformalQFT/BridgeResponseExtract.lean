import ConformalQFT.BridgeResponseFamily

/-! B11 on periodic fields. At most one left factor contains the
anchor. In a nonsingleton family a second factor, possibly a crossing
extraction, supplies the discount. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Adj JetBd Disk Pol diskRate jpCost atCost)
open Cluster Polymer Extraction Reblock ActBound
open Mesh.Quotient.Marks (charge tagged charge_product discount_gain rawCost changed
  objectCost object_nonneg rate_pos jp_reduce tagged_eq extract_first diffTerm Items options spanAt)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
attribute [local instance high] siteEq

variable {a : ℕ} [NeZero a] {v : Sm → Volume.Site a → ℂ}
    {F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ}
    {J H : Sm → Pol a ℂ} {x : Volume.Site a}
    {h κ r R δ t : ℝ} {w : Pol a ℝ}
    (hd : Disk h κ R v F) (hR : 1 < R) (hr : 0 ≤ r) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (ht : 0 ≤ t) (hv : diskRate R ≤ δ*r) (hw : ∀ Y, 0 ≤ w Y)
    (hu : ∀ Y, JetBd h κ Y (fun φ => H φ Y) (δ*w Y))
    (hj : ∀ Y, JetBd h κ Y (fun φ => J φ Y - H φ Y) (t*w Y))
    (hh : ∀ φ Y, x ∉ Y → J φ Y = H φ Y)

include hd hR hr hδ ht hv hu hj in
lemma tagged_bound (x : Volume.Site a) (Y : Finset (Volume.Site a)) :
    JetBd h κ Y (fun φ => tagged x (fun i => Complex.exp (v φ i))
      (fun W i => Complex.exp (F φ W i)) (J φ) (H φ) Y) (charge x δ t r w Y) := by
  by_cases hy : x ∈ Y
  · simp only [tagged,charge,atCost,if_pos hy,Pi.add_apply,mul_div_cancel₀ _ hδ.1.ne']
    refine (hj Y).mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) ht)
    exact nact_nonneg (fun _ => hr) _
  simp only [tagged,charge,atCost,if_neg hy,mul_one,Pi.add_apply,mul_add,Kt]
  exact (hu Y).sub ((hd.jp_jet hR Y).mono (jp_reduce hδ hR hr hv _))

include hd hR hr hδ ht hv hw hu hj hh
lemma extraction_term (C : Finset (Items a)) (hc : C ⊆ options a)
    (hC : Valid Adj C) (hn : 2 ≤ C.card) :
    JetBd h κ (supp spanAt C) (fun φ => changed v F J H φ C)
      (δ*t * ∏ z ∈ C, objectCost w r z) := by
  let A := supp spanAt C
  let Y := Polymer.U C.toLeft
  let g := fun Z φ => tagged x (fun i => Complex.exp (v φ i))
    (fun W i => Complex.exp (F φ W i)) (J φ) (H φ) Z
  have hcost := prod_nonneg (s := C) (f := objectCost w r) fun i _ => object_nonneg hw hr i
  have h₀ (φ) := tagged_eq (v := fun i => Complex.exp (v φ i))
    (F := fun W i => Complex.exp (F φ W i)) (hh φ) hC
  by_cases hx : x ∈ Polymer.U C.toLeft
  swap
  · refine ((JetBd.zero h κ A).mono (mul_nonneg (mul_nonneg hδ.1.le ht) hcost)).congr ?_
    intro φ _
    simp only [changed,h₀ φ,if_neg hx,zero_mul,Pi.zero_apply]
  have hs : C.toRight ⊆ Volume.small a := fun _ hz => inr_mem_disjSum.mp (hc (mem_toRight.mp hz))
  have hb := hd.inverse_jet hR hs (ConformalPhi4.Step.supp_sdiff_subset C)
  have hb' := hb.mono (pow_le_pow_left₀ (rate_pos hR) hv _)
  have hl := JetBd.prod C.toLeft hC.1 (u := g) (B := charge x δ t r w)
    (fun Z _ => tagged_bound hd hR hr hδ ht hv hu hj x Z)
  have he := hl.mul hb' disjoint_sdiff
  have hsub : Y ⊆ A := by
    intro i hi
    obtain ⟨W,hW,hi⟩ := mem_U.mp hi
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hW,hi⟩
  have he' : JetBd h κ A (fun φ => (∏ Z ∈ C.toLeft, g Z φ) *
      (Extraction.wt (newW (fun i => Complex.exp (v φ i))
        (fun W i => Complex.exp (F φ W i)) (Volume.small a)) (A \ Y) *
        ∏ W ∈ C.toRight, (Extraction.wt (fun i => (Complex.exp (F φ W i))⁻¹)
          ((A \ Y).filter (· ∈ W)) - 1)))
      ((∏ Z ∈ C.toLeft, charge x δ t r w Z) * (δ*r)^C.toRight.card) := by
    convert! he using 1
    exact (union_sdiff_of_subset hsub).symm.trans (by congr!)
  rw [charge_product hC hx] at he'
  refine (he'.mono (mul_le_mul_of_nonneg_right (discount_gain hδ ht hn) hcost)).congr ?_
  intro φ _
  simp only [changed,h₀ φ,if_pos hx]
  rfl

theorem extraction_tail (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => Extraction.act Adj spanAt (options a) (changed v F J H φ) X -
        (J φ X - H φ X)) (δ*t * rawCost w r X) := by
  have h₀ (C : Finset (Items a)) (_ : C ⊆ options a) (hn : ¬ Valid Adj C) (φ : Sm) :
      changed v F J H φ C = 0 := by simp only [changed,diffTerm,term,if_neg hn,sub_self]
  have he (φ) : Mesh.Quotient.Marks.first spanAt (options a) (changed v F J H φ) X =
      J φ X - H φ X := extract_first (hh φ) X
  simp_rw [← he]
  exact tail_bound (s := spanAt) (X := X) (G := changed v F J H)
    (mul_nonneg hδ.1.le ht) (object_nonneg hw hr) h₀
    (extraction_term hd hR hr hδ ht hv hw hu hj hh)

end
end ConformalQFT.Lattice.Bridge.Response
