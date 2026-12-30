import ConformalPhi4.WardNeutralChange
import ConformalPhi4.WardNeutralProjection
import ConformalPhi4.WardNeutralEvolution
import ConformalPhi4.WardJoinedRates

/-! The parity-sensitive scalar recursion at arbitrary source time.
The state starts at autonomous depth n, and l is the number of source
steps already performed when that mark was produced. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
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
open Volume
variable {b T K : ℝ} {j : E3 → ℝ} {l : ℕ}
  (Q : ∀ i, Change F (n+i) (Initial.sourceAt P.L (scalingDimension ε) j i) b)
  (hb : 0 ≤ b) (hT : 0 ≤ T)
  (ht : mass j ≤ T * Abstract.shell P.L (scalingDimension ε)^l)
  (hk : 2 * scalarPrice P ≤ K)
  (hu : b*T*unitCap P ≤ K) (hv : b*T^2*unitCap P ≤ K)

include ht in
lemma mass_from (A : D.Dynamics P ε) (i : ℕ) :
    mass (Initial.sourceAt P.L (scalingDimension ε) j i) ≤
      T * Abstract.shell P.L (scalingDimension ε)^(l+i) := by
  have hp := (Initial.shell_bounds A).1
  rw [Initial.sourceAt_mass P.odd.pos,pow_add,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le _)

include I cuts h room hb hT ht hk hu hv in
theorem recursion (v : A.RealV) :
    let P₀ := F.tracePath n (fun i => (Q i).map) v
    Abstract.MarkRecursion K (Abstract.shell P.L (scalingDimension ε))
      (Abstract.rate P.L (scalingDimension ε)) l (fun i => (P₀ i).1)
      (fun i => Anchored.size (P₀ i).2.val) (fun i => Anchored.size (A.realEven (P₀ i).2).val) := by
  intro P₀
  let s := Abstract.shell P.L (scalingDimension ε)
  let q := fun i => (Q i).map
  have hp : 0 < s := (Initial.shell_bounds A).1
  have hstep (i : ℕ) :
      let a := (P₀ i).1
      let w := (P₀ i).2
      let z := q i (F.restore n q v i)
      Anchored.size z.val ≤ K*s^(l+i)*(|a| + Anchored.size w.val) ∧
      Anchored.size (A.realEven z).val ≤ K*(s^(l+i)*Anchored.size w.val + (s^(l+i))^2 * |a|) := by
    intro a w z
    have ht' := mass_from ht A i
    have ht₀ : 0 ≤ mass (Initial.sourceAt P.L (scalingDimension ε) j i) :=
      integral_nonneg fun _ => abs_nonneg _
    have he := numeric_change (a := a) hb hT ht₀ (pow_nonneg hp.le _) ht'
      (apply_nonneg Anchored.size w.val) hu hv
    have hc := F.change_size I cuts h room n i (Q i) hb a w
    exact ⟨hc.1.trans he.1,hc.2.trans he.2⟩
  refine ⟨fun i => apply_nonneg _ _,fun i => even_contract _,?_,?_,?_⟩
  · intro i
    rw [show (P₀ (i+1)).1 - (P₀ i).1 = _ from F.trace_scalar n q v i]
    exact (F.relative_bound I cuts h room n i _).trans
      (mul_le_mul_of_nonneg_right hk (apply_nonneg _ _))
  · intro i
    rw [show (P₀ (i+1)).2 = _ from F.trace_rest n q v i,Submodule.coe_add]
    exact (map_add_le_add _ _ _).trans (add_le_add
      (F.projected_bounds I cuts h room n i (P₀ i).2).1 (hstep i).1)
  · intro i
    rw [show (P₀ (i+1)).2 = _ from F.trace_rest n q v i,map_add,Submodule.coe_add]
    exact (map_add_le_add _ _ _).trans (add_le_add
      (F.projected_bounds I cuts h room n i (P₀ i).2).2 (hstep i).2)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
