import ConformalPhi4.WardCanonicalPath
import ConformalPhi4.WardRunTerminal

/-! One projected source sequence through the fixed prefix and all
subsequent layers, with its exact recurrence retained. -/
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

include F I cuts h room hu hs hT hc in
theorem canonical_sequence {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hk : initialBudget D U M T r ≤ K) (n : ℕ) :
    let l := r+1
    let j := sourceAt P.L (scalingDimension ε) (f ∘ euclid)
    ∃ c b e : ℕ → ℝ, ∃ w : ℕ → A.RealV, Abstract.Source K σ ρ₀ c b e ∧ |c 0| + b 0 ≤ K ∧
      (∀ i < l, c i = 0 ∧ b i = prefixPrice D U M T r ∧ e i = prefixPrice D U M T r) ∧
      c l = 0 ∧ (w 0).val.val = Initial.run A g m n r f l ∧
      ∀ i, let d := c (l+(i+1)) - c (l+i); let k := n+l+i;
        b (l+i) = Anchored.size (w i).val ∧ e (l+i) = Anchored.size (A.realEven (w i)).val ∧
        d = F.scalarR k (w i) ∧
        ∃ Q : Change F k (j (l+i)) (sourceBound U.src T),
          w (i+1) = F.residualStep Q (c (l+i)) d (F.unitR k) (F.unitR (k+1)) (w i) := by
  intro l j
  obtain ⟨h₁,h₀⟩ := max_le_iff.mp hk
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₀
  obtain ⟨v,hv,ha⟩ := finite_start F.critical F.units hf hr hu n ht
  have hj := (located_iterate ((encloses_blocks hr hf.1).located hf.compact) P.odd
    (scalingDimension ε) l).1
  have hm : mass (j l) ≤ T * σ^l := by
    unfold j
    rw [sourceAt_mass P.odd.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (pow_nonneg (shell_bounds A).1.le _)
  let Q := fun i => (F.source_path hT hm hu.source hs hj (n+l) i).some
  let p := F.route (n+l) (fun i => (Q i).map) v
  let c := fun i => (p i).1
  let w := fun i => (p i).2
  let b := fun i => Anchored.size (w i).val
  let e := fun i => Anchored.size (A.realEven (w i)).val
  let t := prefixPrice D U M T r
  have hq : Abstract.MarkRecursion K σ ρ₀ l c b e :=
    F.route_recursion I cuts h room hT h₁ hc Q hm v
  have hB := budget A ((price_one _ _ _).trans h₁)
  have hpre := hq.prefix hB (prefix_room A h₂) rfl ha
  refine ⟨Abstract.prepend l 0 c,Abstract.prepend l t b,Abstract.prepend l t e,w,
    hpre.source hB,?_,?_,?_,hv,?_⟩
  · simp only [Abstract.prepend_before _ _ (show 0 < l by unfold l; omega),abs_zero,zero_add]
    exact h₃
  · intro i hi
    simp only [Abstract.prepend_before _ _ hi,true_and]
    exact ⟨rfl,rfl⟩
  · change Abstract.prepend l 0 c (l+0) = 0
    rw [Abstract.prepend_at]; rfl
  · intro i
    simp only [Abstract.prepend_at]
    have hp := F.route_step Q v i
    refine ⟨rfl,rfl,hp.1,?_⟩
    have heq : j (l+i) = sourceAt P.L (scalingDimension ε) (j l) i :=
      (source_add _ _ _ _ _).symm
    rw [heq]
    exact ⟨Q i,hp.2⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
