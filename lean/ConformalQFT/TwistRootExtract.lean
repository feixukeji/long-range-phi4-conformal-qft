import ConformalQFT.TwistRootContour

/-! Extraction on arbitrary quotient supports, using the same numerical
majorant as `Volume.step_sum`. The inverse contour is restricted to the
uncovered part, hence pays no second regulator on the occupied blocks. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN Extraction Polymer ActBound
open Volume (along Adj Pol reg reg_pos small shiftBlock diskRate jpCost)
noncomputable section
set_option maxHeartbeats 1600000
local instance (priority := high) rootExtractEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {h κ R : ℝ}
    {v : Sm → Volume.Site a → ℂ} {F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ}
    {T : Finset (Finset (Volume.Site a))} {X : Finset (Volume.Site a)}
    (hd : Disk h κ R v F) (hR : 1 < R)
include hd hR

theorem Disk.jp_jet (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => Extraction.wt (fun i => Complex.exp (v φ i)) X *
      Jp Adj (fun W i => Complex.exp (F φ W i)) (small a) X) (jpCost a (diskRate R) X) := by
  unfold Jp jpCost nact Extraction.act
  simp only [mul_sum,if_true,prod_const]
  apply JetBd.sum
  intro B hb
  have he : U B = X := (mem_filter.mp hb).2
  have ht : B ⊆ small a := mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1
  have hn : B.Nonempty := (mem_filter.mp (mem_filter.mp hb).1).2.1
  refine (hd.contour hR ht he.symm.subset hn (b := 0) (e := 1) (by simp) (by simp)).congr ?_
  intro φ _
  simp only [shiftBlock,zero_mul,sum_const_zero,add_zero,one_mul,Extraction.wt]
  refine congrArg (_ * ·) (prod_congr rfl fun W hw => ?_)
  have hh : X.filter (· ∈ W) = W := by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp fun hi => he ▸ mem_U.mpr ⟨_,hw,hi⟩
  rw [hh,Complex.exp_sum]

theorem Disk.inverse_jet (ht : T ⊆ small a) (hx : X ⊆ U T) :
    JetBd h κ X (fun φ => Extraction.wt
      (newW (fun i => Complex.exp (v φ i)) (fun W i => Complex.exp (F φ W i)) (small a)) X *
      ∏ W ∈ T, (Extraction.wt (fun i => (Complex.exp (F φ W i))⁻¹) (X.filter (· ∈ W)) - 1))
      (diskRate R ^ T.card) := by
  rcases T.eq_empty_or_nonempty with he|hne
  · subst T
    have he : X = ∅ := eq_empty_of_forall_notMem fun i hi => by simpa [U] using hx hi
    subst X
    simp only [Extraction.wt,prod_empty,card_empty,pow_zero,mul_one]
    exact JetBd.one _ _
  refine (hd.contour hR ht hx hne (b := 1) (e := -1) (by simp) (by simp)).congr ?_
  intro φ _
  simp only [shiftBlock,one_mul,Complex.exp_add,Complex.exp_sum,neg_one_mul,
    Complex.exp_neg,newW,Extraction.wt,prod_inv_distrib]
  congr!

theorem Disk.extracted {K : Sm → Pol a ℂ} {k : Pol a ℝ}
    (hk : ∀ Y, JetBd h κ Y (fun φ => K φ Y) (k Y)) (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => extr Adj univ (fun i => Complex.exp (v φ i)) (K φ)
      (fun W i => Complex.exp (F φ W i)) (fun W i => (Complex.exp (F φ W i))⁻¹) (small a) X)
      (nact Adj (Sum.elim id id) ((polys univ).disjSum (small a))
        (Valid Adj) (Sum.elim (k + jpCost a (diskRate R)) (fun _ => diskRate R)) X) := by
  let g := fun φ W i => Complex.exp (F φ W i)
  let u := fun φ i => Complex.exp (v φ i)
  let H := fun Y φ => Kt Adj (u φ) (K φ) (g φ) (small a) Y
  have hH (Y) : JetBd h κ Y (H Y) ((k + jpCost a (diskRate R)) Y) :=
    (hk Y).sub (hd.jp_jet hR Y)
  unfold extr
  refine JetBd.act (G := fun φ => term Adj (u φ) (K φ) (g φ)
    (fun W i => (g φ W i)⁻¹) (small a)) (fun B _ hn φ => if_neg hn) ?_ X
  intro B hc hv _
  let A := supp (Sum.elim id id) B
  let Y := U B.toLeft
  have ht : B.toRight ⊆ small a := fun _ hw => inr_mem_disjSum.mp (hc (mem_toRight.mp hw))
  have hb := hd.inverse_jet hR ht (ConformalPhi4.Step.supp_sdiff_subset B)
  have hl := JetBd.prod B.toLeft hv.1 (u := H) (fun Y _ => hH Y)
  have he := hl.mul hb disjoint_sdiff
  have hsub : Y ⊆ A := by
    intro i hi
    obtain ⟨W,hw,hW⟩ := mem_U.mp hi
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hw,hW⟩
  have he' : JetBd h κ A (fun ψ => (∏ Z ∈ B.toLeft, H Z ψ) *
      (Extraction.wt (newW (u ψ) (g ψ) (small a)) (A \ Y) * ∏ W ∈ B.toRight,
        (Extraction.wt (fun i => (g ψ W i)⁻¹) ((A \ Y).filter (· ∈ W)) - 1)))
      ((∏ Z ∈ B.toLeft, (k + jpCost a (diskRate R)) Z) * diskRate R ^ B.toRight.card) := by
    convert! he using 1
    exact (union_sdiff_of_subset hsub).symm.trans (by congr!)
  rw [ConformalPhi4.Step.prod_sum_elim,prod_const]
  refine he'.congr ?_
  intro φ _
  rw [term,if_pos hv,← mul_assoc,mul_comm (∏ _ ∈ B.toLeft, _)]
  congr 1
  refine prod_congr rfl fun W hw => ?_
  have hw' : W ⊆ A := fun i hi => mem_biUnion.mpr ⟨_,mem_toRight.mp hw,hi⟩
  have heq : (A \ Y).filter (· ∈ W) = W \ Y := by
    ext i
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun hh => ⟨hh.2,hh.1.2⟩,fun hh => ⟨⟨hw' hh.1,hh.2⟩,hh.1⟩⟩
  change Extraction.wt _ ((A \ Y).filter (· ∈ W)) - 1 = _
  rw [heq]; rfl

end
end ConformalQFT.Lattice.Mesh.Quotient
