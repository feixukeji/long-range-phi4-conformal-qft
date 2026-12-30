import ConformalPhi4.WardRemainingValues
import ConformalPhi4.WardContactTerminal

/-! At the last layer the unit and the collected contact reconstruct
the single insertion, even when the anchors touch. -/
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
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)
variable {a a₀ : ℝ} (Q : Change F k j (sourceBound U.src T)) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y a) (Z : MergeMap A g m k 0 Δ₀ y a₀)

include F hε hl hy in
theorem end_single (k : ℕ) (j : E3 → ℝ) (v : RealAt A y) {t : ℝ} (hv : Spare v.val t) :
    F.singleValue k 0 j v = readReal g m k v := by
  have hb : EndPoint.Level {Δ₀} := by simp [EndPoint.Level,Δ₀]
  obtain ⟨z,hz,_⟩ := collect_spare F.critical hy (Wick.single_poly P.L (show Δ₀.lev = 0 from rfl))
    F.small F.units (Or.inl rfl) v hv hv.even (mem_union_left _ (mem_singleton_self Δ₀)) k
  have he := contact_terminal F.critical hε hl (x := Δ₀) rfl hy k hb v.val hz
  rw [hz] at he
  rw [singleValue,pairValue,pairRead,endpointPair_eq,unit_merge F.critical hε hl rfl hy k hb
    (F.unit_data k) v.val,Complex.sub_re,finalValue,propagate,Nat.add_zero,he,sub_add_cancel]
  rfl

include F hε hl hy in
theorem end_connected (k : ℕ) (j : E3 → ℝ) (w : A.RealV) (v : RealAt A y)
    {d : ℝ} (hd : d = 0 ∨ BlockGap {Δ₀} {y} d) :
    |pairValue g m k 0 j w v - result A g m k 0 j w * readReal g m k v| ≤
      4 * (2:ℝ)^(-d/2) * Anchored.size (A.realEven w).val * Anchored.size v.val :=
  endpoint_tail F.critical hε hl hy F.small k hd w v

include F I cuts in
theorem end_unit (k : ℕ) (j : E3 → ℝ) : result A g m k 0 j (F.unitR k) = 1 :=
  F.eval_unit I cuts k

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
