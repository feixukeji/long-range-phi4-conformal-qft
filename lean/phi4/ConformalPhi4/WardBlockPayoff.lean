import ConformalPhi4.WardBlockPairTail

/-! Propagate both endpoints through every merge, including the final separate term. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} 
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) payoffTailEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)


def lastSite (L : ℕ) [NeZero L] (q : ℕ) :
    (l : ℕ) → Site (sideAt L q l) → Site (q+3)
  | 0, i => i
  | l+1, i => lastSite L q l (parent (sideAt L q l) L i)

def oneBudget (A : D.Dynamics P ε) :
    ℕ → (E3 → ℝ) → ℝ → ℝ
  | 0, _, b => b
  | l+1, j, b => oneBudget A l (nextSource P.L (scalingDimension ε) j)
      (markBound P (markScale A j) b 0)

def twoBudget (A : D.Dynamics P ε) :
    ℕ → (E3 → ℝ) → ℝ → ℝ → ℝ
  | 0, _, b, c => clusterFactor P ε * (b*c)
  | l+1, j, b, c =>
    let u := nextSource P.L (scalingDimension ε) j
    let e := markBound P (markScale A j) b c
    twoBudget A l u e (markBound P (markScale A 0) c 0) + oneBudget A l u e

variable {i t : Site (a*P.L)} {w w' : Activities (a*P.L)}

lemma at_one (hi : At i w) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) :
    At (parent a P.L i) (torusOne a A g m n j w) := by
  intro Y hY; funext φ
  exact Slice.linear_at _ _ _ (weight_at A φ _ hi) _ hY

lemma at_merge (hi : At i w) (ht : At t w') (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (j : E3 → ℝ) :
    At (parent a P.L t) (torusMerge a A g m n j w w') := by
  intro Y hY; funext φ
  have hl : At t (inNoise (L := P.L) ε φ w') := by
    intro X hX; funext ζ; simp [inNoise,ht X hX]
  exact (Slice.joint_at _ _ _ (weight_at A φ _ hi) hl).2 _ hY

variable {q l d : ℕ} (hq : 29 ≤ q+3) {b c : ℝ} {j : E3 → ℝ} {S : Finset Blk}
    {u v : Activities (sideAt P.L q l)} {i t : Site (sideAt P.L q l)}

include hc room he rt hq
theorem payoff_single_decay (n : ℕ)
    (hj : Located S j) (hu : NormBound A (2*P.κ) u b) (hs : Carries u S)
    (hi : At i u) (ht : At t u)
    (hd : Spans (lastSite P.L q l i) (lastSite P.L q l t) d) :
    2^d * ‖payoff₁ A g m q l n j u‖ ≤ oneBudget A l j b := by
  induction l generalizing n j S b with
  | zero => exact markRatio_decay hc hq rt hu hi hd ht n
  | succ l ih =>
    have ha := hq.trans (sideAt_ge P.odd.pos q l)
    have hp := torusOne_bound room ha he hc n hj.1 (hs.source P.odd hj) hu hi
    rw [payoff₁_step,oneBudget]
    exact ih (n+1) (hj.next P.odd _) hp.double (hs.one _ _ _ _ _)
      (at_one hi _ _ _ _ _) (at_one ht _ _ _ _ _) hd

theorem payoff_pair_decay (n : ℕ)
    (hj : Located S j) (hu : NormBound A (2*P.κ) u b) (hv : NormBound A (2*P.κ) v c)
    (hs : Carries u S) (hi : At i u) (ht : At t v)
    (hd : Spans (lastSite P.L q l i) (lastSite P.L q l t) d) :
    2^d * ‖payoff₂ A g m q l n j u v - payoff₁ A g m q l n j u * payoff₁ A g m q l n 0 v‖ ≤
      twoBudget A l j b c := by
  induction l generalizing n j S b c with
  | zero => exact pairRatio_decay hc hq rt hu hv hi ht hd n
  | succ l ih =>
    have ha := hq.trans (sideAt_ge P.odd.pos q l)
    obtain ⟨hu',hm⟩ := marked_bounds room ha he hc n hj.1 (hs.source P.odd hj) hu hv hi ht
    have hv' := torusOne_bound room ha he hc n (located_zero ∅).1 (supports_nothing _) hv ht
    have hs' := hj.next P.odd (scalingDimension ε)
    have h₁ := ih (n+1) hs' hu'.double hv'.double (hs.one _ _ _ _ _)
      (at_one hi _ _ _ _ _) (at_one ht _ _ _ _ _) hd
    have h₂ := payoff_single_decay hc room rt he hq (n+1) hs' hm.double
      (hs.merged ht _ _ _ _ _) (i := parent _ P.L i)
      (fun Y hY => funext fun φ => (Slice.joint_at _ _ _ (weight_at A φ j hi)
        (show At t (inNoise (L := P.L) ε φ v) from by
          intro X hX; funext ζ; simp [inNoise,ht X hX])).1 _ hY)
      (at_merge hi ht _ _ _ _ _) hd
    rw [payoff₂,payoff₁_step,payoff₁_step,next_zero,twoBudget]
    rw [add_sub_right_comm]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add h₁ h₂)

end
end ConformalPhi4.Volume
