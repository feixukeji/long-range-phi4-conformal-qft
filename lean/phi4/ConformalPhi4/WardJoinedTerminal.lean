import ConformalPhi4.WardJoinedRecursion

/-! A joined mark already anchored at the origin is propagated by the
actual source sequence. The value is the real part of the specified
normalized terminal sum. -/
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

def result (A : D.Dynamics P ε) (g m : ℝ) (n i : ℕ) (j : E3 → ℝ) (v : A.RealV) :=
  (terminal A g m (n+i) (Initial.propagate A g m n j v.val.val i)).re

include I h in
lemma trace_value (v : A.RealV) (i : ℕ) :
    let p := F.tracePath n (fun i => (Q i).map) v i
    |result A g m n i j v - p.1| ≤ Anchored.size (A.realEven p.2).val := by
  intro p
  let V := terminalMap A (I.bound (n+i))
  have he : result A g m n i j v = V (p.1 • F.neutral n i + p.2) := by
    unfold result
    rw [← F.restore_eq n v Q i]
    rfl
  have hu : V (F.neutral n i) = 1 := F.neutral_value h _ _
  rw [he,map_add,map_smul,hu,smul_eq_mul,mul_one,add_sub_cancel_left]
  have hv : V (A.realEven p.2) = V p.2 := terminal_even _ _
  rw [← hv]
  exact (terminal_star (I.bound (n+i)) (A.realEven p.2)).trans (star_le (A := A) F.small (A.realEven p.2).val)

include F I cuts h room Q hb hT ht hk hu hv in
theorem joined (hK : 1 ≤ K) (v : A.RealV) (i : ℕ) :
    Abstract.Joined K (Abstract.shell P.L (scalingDimension ε)) (Abstract.rate P.L (scalingDimension ε))
      l i (Anchored.size (A.realEven v).val) (Anchored.size v.val) (result A g m n i j v) := by
  have hp := Initial.shell_bounds A
  have hp' : Abstract.Budget K (Abstract.shell P.L (scalingDimension ε))
      (Abstract.rate P.L (scalingDimension ε)) :=
    ⟨hK,hp.1,Real.rpow_lt_rpow_of_exponent_lt P.L1
      (lt_add_of_pos_right _ (by norm_num [Abstract.η])),rate_lt A⟩
  have hr := F.recursion I cuts h room Q hb hT ht hk hu hv v
  exact hr.joined hp' (by rw [tracePath]) (F.trace_value I h Q v i)

def runPrice (P : Plan N) (b T : ℝ) :=
  max (max 1 (2*scalarPrice P)) (max (b*T*unitCap P) (b*T^2*unitCap P))

lemma price_one (P : Plan N) (b T : ℝ) : 1 ≤ runPrice P b T :=
  (le_max_left _ _).trans (le_max_left _ _)

variable {S : SourcePlan P} (R : S.Ready D ε) (hs : S.Small ε)
  (hj : Ward1.BC j)

include F R hs hj hT ht in
lemma source_path (n : ℕ) :
    ∀ i, Nonempty (Change F (n+i) (Initial.sourceAt P.L (scalingDimension ε) j i)
      (sourceBound S T)) := by
  have h₁ := Initial.shell_bounds A
  have h₂ (i) : Ward1.BC (Initial.sourceAt P.L (scalingDimension ε) j i) := by
    induction i with
    | zero => exact hj
    | succ i ih =>
      rw [Initial.sourceAt_succ]
      exact BoxStep.nextSource_BC (zero_lt_one.trans P.L1) _ ih
  exact fun i => F.change R hs (h₂ i) ((mass_from ht A i).trans
    (mul_le_of_le_one_right hT (pow_le_one₀ h₁.1.le h₁.2.le))) (n+i)

include F I cuts h room R hs hj hT ht in
theorem actual_joined (hK : runPrice P (sourceBound S T) T ≤ K)
    (n i : ℕ) (v : A.RealV) :
    Abstract.Joined K (Abstract.shell P.L (scalingDimension ε)) (Abstract.rate P.L (scalingDimension ε))
      l i (Anchored.size (A.realEven v).val) (Anchored.size v.val) (result A g m n i j v) := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hb
  let Q := fun i => (F.source_path hT ht R hs hj n i).some
  exact F.joined I cuts h room Q (sourceBound_pos S T).le hT ht h₂ h₃ h₄ h₁ v i

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
