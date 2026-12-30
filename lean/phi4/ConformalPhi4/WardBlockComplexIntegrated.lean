import ConformalPhi4.WardBlockComplexExtraction

/-! Uniform charge for a perturbed fluctuation, using the regulator only on occupied sites. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) complexIntegratedEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A)

open Reblock ActBound
variable {k : Pol (a*P.L) ℝ}
  (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (diskPatch A g m n x z (a*P.L) Y) (k Y))
  (hn : ∀ Y, 0 ≤ k Y)

include hc hx hz hk hn in
lemma complex_product {C : Finset (Finset (Site (a*P.L)) ⊕ Site (a*P.L))}
    {X : Finset (Site a)} (ho : Ok Adj C) (hs : occ C ⊆ children P.L X)
    (hp : φ ∈ periodicSet a) {f : Sm} (hf : Direction A.S.rg.h X f)
    {ζ : Sm} (hζ : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    let H := fun t : ℝ => diskProduct A g m n x (φ+t • f) C.toLeft C.toRight ζ z
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ C.toLeft, k Y) * pCost A ^ C.toRight.card) *
        jr A (occ C) (down P.L ε φ) ζ := by
  intro H
  let B := fun Y (t : ℝ) => inNoise (L := P.L) ε (φ+t • f) (diskPatch A g m n x z (a*P.L)) Y ζ
  let G := fun i (t : ℝ) => (discSlice a A g m n x z (φ+t • f)).p i ζ
  let ψ := down P.L ε φ
  have hB (Y) (hY : Y ∈ C.toLeft) := shifted_jet A hp hf hζ hk hn
    (Y := Y) (fun _ hi => hs (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩)))
  have hG (i) (hi : i ∈ C.toRight) := complex_p_jet hc hx hz n hp hf hζ
    (j := i) (mem_child_chart.mp (hs (mem_union_right _ hi)))
  have h₁ : ∀ Y ∈ C.toLeft, ContDiff ℝ 9 (B Y) := fun _ hY => (hB _ hY).1
  have h₂ : ∀ i ∈ C.toRight, ContDiff ℝ 9 (G i) := fun _ hi => (hG _ hi).1
  have h₃ : Jn 9 (fun t => ∏ Y ∈ C.toLeft, B Y t) 0 ≤
      (∏ Y ∈ C.toLeft, k Y) * jr A (U C.toLeft) ψ ζ := by
    rw [family_jr A ho.1,← prod_mul_distrib]
    exact (Jn_prod_le _ h₁ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hy => (hB _ hy).2))
  have h₄ : Jn 9 (fun t => ∏ i ∈ C.toRight, G i t) 0 ≤
      pCost A ^ C.toRight.card * jr A C.toRight ψ ζ := by
    rw [jr,← prod_const,← prod_mul_distrib]
    exact (Jn_prod_le _ h₂ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hi => (hG _ hi).2))
  have hs := contDiff_prod h₁
  have ht := contDiff_prod h₂
  refine ⟨hs.mul ht,(Jn_mul_le hs ht 0).trans ((mul_le_mul h₃ h₄ (Jn_nonneg ..)
    ((Jn_nonneg ..).trans h₃)).trans ?_)⟩
  rw [mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => hn _)
    (pow_nonneg (pCost_pos A).le _))
  have he : jr A (occ C) ψ ζ = jr A (U C.toLeft) ψ ζ * jr A C.toRight ψ ζ := by
    unfold jr occ
    convert prod_union (f := fun x => Mode.joint.reg 6 P.κ (alpha A) ψ ζ (lower P.L rep x)) ho.2.symm using 1
    congr!
  rw [← he]

include hc hx hz ha room hk hn in
lemma complex_integrated (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (discSlice a A g m n x z φ).integrated
      (lawAt A a) (inNoise (L := P.L) ε φ (diskPatch A g m n x z (a*P.L))) X)
      (fluctCost a P.L 12 (pCost A) k X) := by
  unfold Slice.integrated 𝒮 fluctCost nact Extraction.act
  apply JetBd.sum
  intro C hC
  obtain ⟨⟨hs,ht⟩,he⟩ := by simpa only [mem_filter,mem_powerset] using hC
  by_cases ho : Ok Adj C
  swap
  · simp only [wgt,if_neg ho]
    exact JetBd.zero _ _ _
  rw [if_pos ho]
  subst X
  let Z := supp (cl (parent a P.L)) C
  have hu : occ C ⊆ children P.L Z := fun _ h => mem_child_chart.mpr (mem_supp_cl h)
  let G := fun ψ ζ => diskProduct A g m n x ψ C.toLeft C.toRight ζ z
  have hm (ψ) : Measurable (G ψ) :=
    diskProduct_meas hc hx hz (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)) room.toRoom
      C.toLeft C.toRight n ψ
  have law := lawAt_spec A a
  have := law.1
  have hr : CubeBound (lawAt A a) (fun _ => 1) := by
    refine ⟨fun _ => le_rfl,by simp,by simp⟩
  have hp := (pCost_pos A).le
  have hb := mul_nonneg (prod_nonneg (s := C.toLeft) fun Y _ => hn Y) (pow_nonneg hp C.toRight.card)
  have hq := marked_average (by omega) law room.triple hu hr G hm hb (by
    intro ψ hψ f hf ζ hζ
    have h := complex_product hc hx hz hk hn ho hu hψ hf hζ
    refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ hb)⟩
    rw [one_mul]
    exact le_self_pow₀ (show 1 ≤ jr A (occ C) (down P.L ε ψ) ζ from
      one_le_prod (fun _ _ => jr_unit _ _ _ _)) (by decide))
  have hprice := marked_cost (parent a P.L) C hs ht.1 hn hp (T := 1) zero_le_one
  rw [mul_one,one_mul] at hprice
  refine JetBd.mono ?_ hprice
  intro ψ hψ f hf
  let I := units (parent a P.L) univ Z \ occ C
  have hi : ∀ j ∈ I, parent a P.L j ∈ Z := by
    intro j h
    have hj := (mem_sdiff.mp h).1
    exact (mem_filter.mp hj).2
  obtain ⟨h₁,h₂⟩ := hq ψ hψ f hf
  obtain ⟨h₃,h₄⟩ := complex_uncovered_jet hc hx hz room n hψ hf I hi
  simp only [wgt,if_pos ho,Pi.mul_apply,Finset.prod_apply]
  refine ⟨h₁.mul h₃,(Jn_mul_le h₁ h₃ 0).trans ?_⟩
  refine (mul_le_mul h₂ h₄ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq ?_
  exact mul_right_comm _ _ _

def diskOutput (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (x : A.Tangent) (z : ℂ) : Activities a :=
  fun Y φ => (discSlice a A g m n x z φ).output (lawAt A a)
    (inNoise (L := P.L) ε φ (diskPatch A g m n x z (a*P.L))) Y

include hc hx hz ha room hk hn in
theorem complex_output (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (diskOutput a A g m n x z X)
      (stepCost a P.L 12 (pCost A) (diskRate (diskRadius A)) k X) := by
  refine c_actual_extract_jet hc hx hz ha n room.disk (lawAt A a)
    (fun φ => inNoise (L := P.L) ε φ (diskPatch A g m n x z (a*P.L))) ?_
    (complex_integrated hc hx hz ha room hk hn) X
  refine fun Y => nact_nonneg ?_ Y
  rintro (W|i)
  · exact mul_nonneg (by positivity) (hn W)
  exact mul_nonneg (by norm_num) (pCost_pos A).le

end
end ConformalPhi4.Volume
