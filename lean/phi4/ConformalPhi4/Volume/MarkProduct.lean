import ConformalPhi4.Volume.MarkWeights

/-! Joint marked estimate on a compatible family. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical Cluster Polymer Reblock Extraction

local instance (priority := high) mkprodEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m t : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {x y : Site (a*P.L)} {r : Sm → ℝ} {k : Pol (a*P.L) ℝ}
  {K : Sm → Activities (a*P.L)} {X : Finset (Site a)}

def parentCost (a L : ℕ) (x y : Site (a*L)) (t : ℝ) :=
  twoCost (parent a L x) (parent a L y) t

variable (h : A.Critical g m) (n : ℕ)
    (hk : Charge a A x y t r K k) (ht : 1 ≤ t)
    {C : Finset (Finset (Site (a*P.L)) ⊕ Site (a*P.L))}
    (ho : Ok Adj C) (hc : occ C ⊆ children P.L X)
    {φ f ζ : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) (hr : 1 ≤ r ζ)

include hk ht ho hc hp hf hz hr in
theorem Charge.left :
    let g := fun s : ℝ => ∏ Y ∈ C.toLeft, K (φ+s • f) Y ζ
    ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤
      ((∏ Y ∈ C.toLeft, k Y) * parentCost a P.L x y t X * r ζ) *
      jr A (U C.toLeft) (down P.L ε φ) ζ ^ 2 := by
  intro g
  have hy (Y) (hY : Y ∈ C.toLeft) : Y ⊆ children P.L X :=
    fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨Y,hY,hi⟩))
  let G := fun Y (s : ℝ) => K (φ+s • f) Y ζ
  have he (Y) (hY : Y ∈ C.toLeft) := hk.2.2 X Y (hy Y hY) φ hp f hf ζ hz
  have hd : ∀ Y ∈ C.toLeft, ContDiff ℝ 9 (G Y) := fun Y hY => (he Y hY).1
  refine ⟨contDiff_prod hd,(Jn_prod_le C.toLeft hd 0).trans ?_⟩
  have hh := prod_le_prod (s := C.toLeft) (f := fun Y => Jn 9 (G Y) 0)
    (fun _ _ => Jn_nonneg ..) (fun Y hY => (he Y hY).2)
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_pow,twoCost_prod _ _ _ ho.1,
    atCost_prod _ _ ho.1,← family_jr A ho.1] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hw : twoCost x y t (U C.toLeft) ≤ parentCost a P.L x y t X :=
    twoCost_map _ (fun _ hi => mem_child_chart.mp (hc (mem_union_left _ hi))) ht x y
  have hh' : atCost x (r ζ) (U C.toLeft) ≤ r ζ := by
    unfold atCost; split <;> first | exact le_rfl | exact hr
  have hn := prod_nonneg (s := C.toLeft) (fun Y _ => hk.1 Y)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw hn) hh' (zero_le_one.trans (atCost_one hr _ _))
    (mul_nonneg hn (zero_le_one.trans (twoCost_one ht _ _ _)))

include h hk ht ho hc hp hf hz hr in
theorem Charge.product :
    let g := fun s : ℝ => integrand A g m n K C.toLeft C.toRight (φ+s • f) ζ
    ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤
      ((∏ Y ∈ C.toLeft, k Y) * pCost A ^ C.toRight.card * parentCost a P.L x y t X) *
        (r ζ * jr A (occ C) (down P.L ε φ) ζ ^ 2) := by
  intro G
  let ψ := down P.L ε φ
  let B := fun i (s : ℝ) => (actual a A g m n (φ+s • f)).p i ζ
  have hB (i) (hi : i ∈ C.toRight) := p_jet h n hp hf hz
    (x := i) (mem_child_chart.mp (hc (mem_union_right _ hi)))
  have hd : ∀ i ∈ C.toRight, ContDiff ℝ 9 (B i) := fun _ hi => (hB _ hi).1
  have hb : Jn 9 (fun s => ∏ i ∈ C.toRight, B i s) 0 ≤
      pCost A ^ C.toRight.card * jr A C.toRight ψ ζ ^ 2 := by
    rw [jr,← prod_pow,← prod_const,← prod_mul_distrib]
    refine (Jn_prod_le _ hd 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) fun i hi =>
      (hB i hi).2.trans ?_)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (jr_unit A _ _ _) (by decide)) (pCost_pos A).le
  obtain ⟨h₁,h₂⟩ := hk.left ht ho hc hp hf hz hr
  have heq : G = fun s : ℝ => (∏ Y ∈ C.toLeft, K (φ+s • f) Y ζ) * ∏ i ∈ C.toRight, B i s := by
    funext s; simp only [G,integrand,B,Pi.mul_apply,Finset.prod_apply]
  rw [heq]
  refine ⟨h₁.mul (contDiff_prod hd),(Jn_mul_le h₁ (contDiff_prod hd) 0).trans
    ((mul_le_mul h₂ hb (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq ?_)⟩
  have he : jr A (occ C) ψ ζ = jr A (U C.toLeft) ψ ζ * jr A C.toRight ψ ζ := by
    unfold jr occ
    convert prod_union (f := fun i => Mode.joint.reg 6 P.κ (alpha A) ψ ζ (lower P.L rep i))
      ho.2.symm using 1
    congr!
  unfold ψ at he ⊢
  rw [he]; ring

end
end ConformalPhi4.Volume
