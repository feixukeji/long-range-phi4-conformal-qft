import ConformalPhi4.WardJoinedTerminal
import ConformalPhi4.WardNeutralFamily

/-! Continue the finite initial segment with exact scalar and residual
coordinates. The source powers are indexed by absolute source time. -/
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

lemma source_add (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (l i : ℕ) :
    sourceAt L Δ (sourceAt L Δ j l) i = sourceAt L Δ j (l+i) := by
  rw [Nat.add_comm,sourceAt,sourceAt,sourceAt,Function.iterate_add_apply]

lemma propagate_add (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ)
    (v : Data A) (l i : ℕ) :
    propagate A g m (n+l) (sourceAt P.L (scalingDimension ε) j l)
      (propagate A g m n j v l) i = propagate A g m n j v (l+i) := by
  induction i with
  | zero => simp [propagate]
  | succ i ih =>
    rw [propagate,ih,source_add,Nat.add_assoc,← Nat.add_assoc l i 1,propagate]

lemma budget (A : D.Dynamics P ε) (hk : 1 ≤ K) :
    Abstract.Budget K (Abstract.shell P.L (scalingDimension ε)) (Abstract.rate P.L (scalingDimension ε)) :=
  ⟨hk,(shell_bounds A).1,Real.rpow_lt_rpow_of_exponent_lt P.L1
    (lt_add_of_pos_right _ (by norm_num [Abstract.η])),rate_lt A⟩

include F I cuts h room hu hs hT hK in
theorem source_tail (n l : ℕ) (v : A.RealV) (hj : Ward1.BC j) (ht : mass j ≤ T) :
    let s := Abstract.shell P.L (scalingDimension ε)
    let j' := sourceAt P.L (scalingDimension ε) j l
    ∃ c : ℕ → ℝ, ∃ w : ℕ → A.RealV, c 0 = 0 ∧ w 0 = v ∧
      Abstract.MarkRecursion K s (Abstract.rate P.L (scalingDimension ε)) l c
        (fun i => Anchored.size (w i).val) (fun i => Anchored.size (A.realEven (w i)).val) ∧
      (∀ i, (c i • F.neutral (n+l) i + w i).val.val =
        propagate A g m (n+l) j' v.val.val i) ∧
      (∀ i, |result A g m (n+l) i j' v - c i| ≤ Anchored.size (A.realEven (w i)).val) := by
  intro s j'
  have hp := (shell_bounds A).1
  have hm : mass j' ≤ T * s^l := by
    unfold j' s
    rw [sourceAt_mass P.odd.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le _)
  have hj' (i : ℕ) : Ward1.BC (sourceAt P.L (scalingDimension ε) j i) := by
    induction i with
    | zero => exact hj
    | succ i ih => rw [sourceAt_succ]; exact BoxStep.nextSource_BC (zero_lt_one.trans P.L1) _ ih
  let Q := fun i => (F.source_path hT hm hu.source hs (hj' l) (n+l) i).some
  let p := F.tracePath (n+l) (fun i => (Q i).map) v
  obtain ⟨ha,hb⟩ := max_le_iff.mp hK
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hb
  have h₂ := (le_max_right _ _).trans ha
  exact ⟨fun i => (p i).1,fun i => (p i).2,rfl,rfl,
    F.recursion I cuts h room Q (sourceBound_pos _ _).le hT hm h₂ h₃ h₄ v,
    F.restore_eq (n+l) v Q,F.trace_value I h Q v⟩

include F I cuts h room hu hs hT hK in
theorem source_run {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (n : ℕ) :
    let l := r+1
    let s := Abstract.shell P.L (scalingDimension ε)
    ∃ c : ℕ → ℝ, ∃ w : ℕ → A.RealV, c 0 = 0 ∧ Anchored.size (w 0).val ≤ prefixPrice D U M T r ∧
      Abstract.MarkRecursion K s (Abstract.rate P.L (scalingDimension ε)) l c
        (fun i => Anchored.size (w i).val) (fun i => Anchored.size (A.realEven (w i)).val) ∧
      (∀ i, (c i • F.neutral (n+l) i + w i).val.val = Initial.run A g m n r f (l+i)) ∧
      (∀ i, |(terminal A g m (n+l+i) (Initial.run A g m n r f (l+i))).re - c i| ≤
        Anchored.size (A.realEven (w i)).val) := by
  intro l s
  obtain ⟨v,he,hv⟩ := finite_start F.critical F.units hf hr hu n ht
  have hj := (encloses_blocks hr hf.1).located hf.compact
  obtain ⟨c,w,hc,hw,ha,h₁,h₂⟩ := F.source_tail I cuts h room hu hs hT hK n l v hj.1 ht
  refine ⟨c,w,hc,hw.symm ▸ hv,ha,?_,?_⟩
  · intro i
    rw [h₁,he,Initial.run,propagate_add]
  · intro i
    have h' := h₂ i
    unfold result at h'
    rw [he,Initial.run,propagate_add] at h'
    exact h'

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
