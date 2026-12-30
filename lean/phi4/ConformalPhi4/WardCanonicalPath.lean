import ConformalPhi4.WardSpareRest

/-! The projected trajectory uses the canonical unit at each step.
This is the representation for pair transport. Joined marks continue
to use the freely propagated unit. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
variable (hc : SmallScalar P B ε) {l : ℕ}
    (Q : ∀ i, Change F (n+i) (sourceAt P.L (scalingDimension ε) j i) (sourceBound U.src T))
    (ht : mass j ≤ T * Abstract.shell P.L (scalingDimension ε)^l)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)

def route (n : ℕ) (q : ℕ → Module.End ℝ A.RealV) (v : A.RealV) : ℕ → ℝ × A.RealV
  | 0 => (0,v)
  | i+1 =>
    let p := route n q v i
    (p.1 + F.scalarR (n+i) p.2, F.restR (n+i) p.2 + q i (p.1 • F.unitR (n+i) + p.2))

lemma route_step (v : A.RealV) (i : ℕ) :
    let p := F.route n (fun i => (Q i).map) v
    let d := (p (i+1)).1 - (p i).1
    d = F.scalarR (n+i) (p i).2 ∧
      (p (i+1)).2 = F.residualStep (Q i) (p i).1 d (F.unitR (n+i)) (F.unitR (n+i+1)) (p i).2 := by
  intro p d
  have hd : d = F.scalarR (n+i) (p i).2 := by
    unfold d p; rw [route]; exact add_sub_cancel_left _ _
  refine ⟨hd,?_⟩
  rw [hd,residualStep,← rest_formula]
  rfl

include I cuts h room hT hK hc ht in
theorem route_recursion (v : A.RealV) :
    let p := F.route n (fun i => (Q i).map) v
    Abstract.MarkRecursion K σ ρ₀ l (fun i => (p i).1)
      (fun i => Anchored.size (p i).2.val) (fun i => Anchored.size (A.realEven (p i).2).val) := by
  intro p
  have hb := (sourceBound_pos U.src T).le
  have hs' := (shell_bounds A).1
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hK
  have hk : scalarPrice P ≤ K := (le_mul_of_one_le_left (scalarPrice_pos P).le
    one_le_two).trans ((le_max_right _ _).trans h₁)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hstep (i : ℕ) :
      let a := (p i).1
      let w := (p i).2
      let z := (Q i).map (a • F.unitR (n+i) + w)
      Anchored.size z.val ≤ K*σ^(l+i)*(|a| + Anchored.size w.val) ∧
      Anchored.size (A.realEven z).val ≤ K*(σ^(l+i)*Anchored.size w.val + (σ^(l+i))^2 * |a|) := by
    intro a w z
    have ht' := mass_from ht A i
    have ht₀ : 0 ≤ mass (sourceAt P.L (scalingDimension ε) j i) :=
      integral_nonneg fun _ => abs_nonneg _
    have he := numeric_change (a := a) hb hT ht₀ (pow_nonneg hs'.le _) ht'
      (apply_nonneg Anchored.size w.val) h₃ h₄
    have hv := F.change_size I cuts h room (n+i) 0 (Q i) hb a w
    exact ⟨hv.1.trans he.1,hv.2.trans he.2⟩
  refine ⟨fun i => apply_nonneg _ _,fun i => even_contract _,?_,?_,?_⟩
  · intro i
    rw [show (p (i+1)).1 - (p i).1 = _ from (F.route_step Q v i).1,← F.scalarR_even]
    exact (F.scalar_bounds hc _ _).2.1.trans (mul_le_mul_of_nonneg_right hk (apply_nonneg _ _))
  · intro i
    have he : (p (i+1)).2 = F.restR (n+i) (p i).2 +
        (Q i).map ((p i).1 • F.unitR (n+i) + (p i).2) := rfl
    rw [he,Submodule.coe_add]
    exact (map_add_le_add _ _ _).trans (add_le_add (F.scalar_bounds hc _ _).2.2.1 (hstep i).1)
  · intro i
    have he : (p (i+1)).2 = F.restR (n+i) (p i).2 +
        (Q i).map ((p i).1 • F.unitR (n+i) + (p i).2) := rfl
    rw [he,map_add A.realEven]
    simp only [← F.restR_even,Submodule.coe_add]
    exact (map_add_le_add _ _ _).trans (add_le_add
      (F.even_gain hc (n+i) (A.realEven (p i).2) (realEven_proj _)) (hstep i).2)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
