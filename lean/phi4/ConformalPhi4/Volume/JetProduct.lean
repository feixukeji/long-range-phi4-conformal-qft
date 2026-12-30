import ConformalPhi4.Volume.JetAverage

/-! Disjointness in the integrand of B9. Every fine regulator occurs
at most once, even on a winding polymer. -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Cluster Polymer Extraction Reblock Classical

local instance (priority := high) jetProdEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {X : Finset (Site a)} {K : Activities (a*P.L)} {k : Pol (a*P.L) ℝ}

omit [NeZero a] [NeZero P.L] in
lemma family_jr (A : D.Dynamics P ε) {S : Finset (Finset (Site (a*P.L)))}
    (hs : PW (Apart Adj) id S) (ψ ζ : Sm) :
    jr A (U S) ψ ζ = ∏ Y ∈ S, jr A Y ψ ζ := by
  unfold jr U
  convert prod_biUnion (f := fun x => Mode.joint.reg 6 P.κ (alpha A) ψ ζ (lower P.L rep x))
    (disjoint_of_pw hs) using 1 <;> congr!

def factors (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (K : Activities (a*P.L))
    (C : Finset (Finset (Site (a*P.L)) ⊕ Site (a*P.L))) (φ : Sm) (ζ : Sm) :=
  (∏ Y ∈ C.toLeft, inNoise (L := P.L) ε φ K Y ζ) *
    ∏ x ∈ C.toRight, (actual a A g m n φ).p x ζ

lemma factors_meas (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (hm : Local K)
    (C : Finset (Finset (Site (a*P.L)) ⊕ Site (a*P.L))) (φ : Sm) :
    Measurable (factors A g m n K C φ) :=
  (Finset.measurable_prod _ fun _ _ => local_meas (hm.noise P.odd ε φ _)).mul
    (Finset.measurable_prod _ fun _ _ => local_meas (actual_local n A g m φ _))

theorem factors_jet (h : A.Critical g m) (n : ℕ) (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (k Y))
    (hn : ∀ Y, 0 ≤ k Y) {C : Finset (Finset (Site (a*P.L)) ⊕ Site (a*P.L))}
    (ho : Ok Adj C) (hc : occ C ⊆ children P.L X)
    (φ : Sm) (hp : φ ∈ periodicSet a) (f : Sm) (hf : Direction A.S.rg.h X f)
    (ζ : Sm) (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    let H := fun t : ℝ => factors A g m n K C (φ+t • f) ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ C.toLeft, k Y) * pCost A ^ C.toRight.card) * wholeReg A X φ ζ := by
  intro H
  let B := fun Y (t : ℝ) => inNoise (L := P.L) ε (φ+t • f) K Y ζ
  let G := fun i (t : ℝ) => (actual a A g m n (φ+t • f)).p i ζ
  let ψ := down P.L ε φ
  have hB (Y) (hY : Y ∈ C.toLeft) := shifted_jet A hp hf hz hk hn
    (Y := Y) (fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩)))
  have hG (i) (hi : i ∈ C.toRight) := p_jet h n hp hf hz
    (x := i) (mem_child_chart.mp (hc (mem_union_right _ hi)))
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
  exact jr_mono A hc ψ ζ

end
end ConformalPhi4.Volume
