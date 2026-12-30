import ConformalQFT.TwistedExtractFirst

/-! The distinguished factor occurs at most once. After deleting the
singleton family, at least one ordinary small factor remains, even
when the other member of the family is a crossing extraction. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities small diskRate jpCost atCost)
open Cluster Polymer Extraction Reblock Ins ActBound
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option Elab.async false
local instance (priority := high) extractBoundEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {v : Sm → Volume.Site a → ℂ}
    {F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ}
    {J H : Sm → Pol a ℂ} {X : Finset (Volume.Site a)} {x : Volume.Site a}
    {h κ r R δ ρ : ℝ} {w : Pol a ℝ}

def charge (x : Volume.Site a) (δ ρ r : ℝ) (w : Pol a ℝ) (Y : Finset (Volume.Site a)) :=
  δ * atCost x (ρ/δ) Y * (w + jpCost a r) Y

lemma charge_product {C : Finset (Items a)} (hc : Valid Adj C) (hx : x ∈ Polymer.U C.toLeft)
    (r : ℝ) (w : Pol a ℝ) (δ ρ : ℝ) :
    (∏ Y ∈ C.toLeft, charge x δ ρ r w Y) * (δ*r)^C.toRight.card =
      δ^C.card * (ρ/δ) * ∏ i ∈ C, objectCost w r i := by
  have he : C.toLeft.card + C.toRight.card = C.card := card_toLeft_add_card_toRight
  unfold charge objectCost
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Volume.atCost_prod x _ hc.1,
    atCost,if_pos hx,ConformalPhi4.Step.prod_sum_elim,prod_const,← he,pow_add,mul_pow]
  ring

lemma discount_gain (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) :
    δ^n * (ρ/δ) ≤ δ*ρ := by
  rw [← mul_div_assoc,div_le_iff₀ hδ.1,mul_right_comm δ ρ]
  refine mul_le_mul_of_nonneg_right ?_ hρ
  rw [← sq]
  exact pow_le_pow_of_le_one hδ.1.le hδ.2 hn

def rawCost (w : Pol a ℝ) (r : ℝ) :=
  nact Adj spanAt (options a) (Valid Adj) (objectCost w r)

def changed (v : Sm → Volume.Site a → ℂ) (F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ)
    (J H : Sm → Pol a ℂ) (φ : Sm) :=
  diffTerm (fun i => Complex.exp (v φ i)) (fun W i => Complex.exp (F φ W i)) (J φ) (H φ)

variable (hd : Disk h κ R v F) (hR : 1 < R) (hr : 0 ≤ r) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (hv : diskRate R ≤ δ*r) (hw : ∀ Y, 0 ≤ w Y)
    (hu : ∀ Y, JetBd h κ Y (fun φ => H φ Y) (δ*w Y))
    (hj : ∀ Y, JetBd h κ Y (fun φ => J φ Y - H φ Y) (ρ*w Y))
    (hh : ∀ φ Y, x ∉ Y → J φ Y = H φ Y)

include hd hR hr hδ hρ hv hu hj in
lemma tagged_bound (x : Volume.Site a) (Y : Finset (Volume.Site a)) :
    JetBd h κ Y (fun φ => tagged x (fun i => Complex.exp (v φ i))
      (fun W i => Complex.exp (F φ W i)) (J φ) (H φ) Y) (charge x δ ρ r w Y) := by
  by_cases hy : x ∈ Y
  · simp only [tagged,charge,atCost,if_pos hy,Pi.add_apply,mul_div_cancel₀ _ hδ.1.ne']
    refine (hj Y).mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hρ)
    exact nact_nonneg (fun _ => hr) _
  simp only [tagged,charge,atCost,if_neg hy,mul_one,Pi.add_apply,mul_add,Kt]
  exact (hu Y).sub ((hd.jp_jet hR Y).mono (jp_reduce hδ hR hr hv _))

include hd hR hr hδ hρ hv hw hu hj hh in
theorem extraction_term (C : Finset (Items a)) (hc : C ⊆ options a)
    (hC : Valid Adj C) (hn : 2 ≤ C.card) :
    JetBd h κ (supp spanAt C) (fun φ => changed v F J H φ C)
      (δ*ρ * ∏ i ∈ C, objectCost w r i) := by
  let A := supp spanAt C
  let Y := Polymer.U C.toLeft
  let t := fun Z φ => tagged x (fun i => Complex.exp (v φ i))
    (fun W i => Complex.exp (F φ W i)) (J φ) (H φ) Z
  have hcost := prod_nonneg (s := C) (f := objectCost w r) fun i _ => object_nonneg hw hr i
  have h₀ (φ) := tagged_eq (v := fun i => Complex.exp (v φ i))
    (F := fun W i => Complex.exp (F φ W i)) (hh φ) hC
  by_cases hx : x ∈ Polymer.U C.toLeft
  swap
  · refine ((JetBd.zero h κ A).mono (mul_nonneg (mul_nonneg hδ.1.le hρ) hcost)).congr ?_
    intro φ _
    simp only [changed,h₀ φ,if_neg hx,zero_mul,Pi.zero_apply]
  have ht : C.toRight ⊆ small a := fun _ hz => inr_mem_disjSum.mp (hc (mem_toRight.mp hz))
  have hb := hd.inverse_jet hR ht (ConformalPhi4.Step.supp_sdiff_subset C)
  have hb' := hb.mono (pow_le_pow_left₀ (rate_pos hR) hv _)
  have hl := JetBd.prod C.toLeft hC.1 (u := t) (B := charge x δ ρ r w)
    (fun Z _ => tagged_bound hd hR hr hδ hρ hv hu hj x Z)
  have he := hl.mul hb' disjoint_sdiff
  have hsub : Y ⊆ A := by
    intro i hi
    obtain ⟨W,hW,hi⟩ := mem_U.mp hi
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hW,hi⟩
  have he' : JetBd h κ A (fun φ => (∏ Z ∈ C.toLeft, t Z φ) *
      (Extraction.wt (newW (fun i => Complex.exp (v φ i))
        (fun W i => Complex.exp (F φ W i)) (small a)) (A \ Y) *
        ∏ W ∈ C.toRight, (Extraction.wt (fun i => (Complex.exp (F φ W i))⁻¹)
          ((A \ Y).filter (· ∈ W)) - 1)))
      ((∏ Z ∈ C.toLeft, charge x δ ρ r w Z) * (δ*r)^C.toRight.card) := by
    convert! he using 1
    exact (union_sdiff_of_subset hsub).symm.trans (by congr!)
  rw [charge_product hC hx] at he'
  refine (he'.mono (mul_le_mul_of_nonneg_right (discount_gain hδ hρ hn) hcost)).congr ?_
  intro φ _
  simp only [changed,h₀ φ,if_pos hx]
  rfl

include hd hR hr hδ hρ hv hw hu hj hh in
theorem extraction_tail (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => Extraction.act Adj spanAt (options a) (changed v F J H φ) X -
        (J φ X - H φ X)) (δ*ρ * rawCost w r X) := by
  have h₀ (C : Finset (Items a)) (_ : C ⊆ options a) (hn : ¬ Valid Adj C) (φ : Sm) :
      changed v F J H φ C = 0 := by simp only [changed,diffTerm,term,if_neg hn,sub_self]
  have he (φ) : first spanAt (options a) (changed v F J H φ) X = J φ X - H φ X :=
    extract_first (hh φ) X
  simp_rw [← he]
  exact tail_bound (s := spanAt) (X := X) (G := changed v F J H)
    (mul_nonneg hδ.1.le hρ) (object_nonneg hw hr) h₀
    (extraction_term hd hR hr hδ hρ hv hw hu hj hh)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
