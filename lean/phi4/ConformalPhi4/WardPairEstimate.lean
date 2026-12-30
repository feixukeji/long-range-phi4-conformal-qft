import ConformalPhi4.WardPairCost

/-! Lemma 3.2 with both costs and the exponential distance gain.
This completes all four hypotheses of the volume interface. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

namespace PairPlan
variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  (hk : Input A P.κ B k) {l : Family A} {B' : Finset Blk}
  (hl : Input A P.κ B' l) {j : E3 → ℝ} (hj : Ward1.BC j)
  {t : ℝ} (ht : mass j ≤ t)
variable {W : Data A} {d p : ℝ}

lemma distance (hB : B.Nonempty) (hB' : B'.Nonempty)
    (hs : AtMark A 1 (B ∪ B') W) (hd : d = 0 ∨ BlockGap B B' d)
    (hp : p ≤ 10) (f : Finset Blk → ℝ≥0∞) (hf : ∀ X, W X = (fun _ => 0) → f X = 0) :
    polymerNorm P.L 1 p f ≤ ENNReal.ofReal ((2:ℝ)^(-d/2)) * polymerNorm P.L 1 11 f := by
  rcases hd with rfl|hd
  · simp only [neg_zero,zero_div,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
    exact polymerNorm_weight_mono (by linarith) _
  refine (merged_distance P.odd.pos (i := 1) hB hB' hd p f (fun X _ h => ?_)).trans
    (mul_le_mul_of_nonneg_left (polymerNorm_weight_mono (by linarith) _) zero_le)
  by_contra hn
  exact h (hf X (funext (hs.2.1 X hn)))

include R H hk hl hj ht in
theorem Ready.distance_bound (n : ℕ) (hp : p ≤ 10)
    (hd : d = 0 ∨ BlockGap (cover P.L B) (cover P.L B') d) :
    let w := merge A g m n j (values k) (values l)
    let a := ENNReal.ofReal (U.cost t * (2:ℝ)^(-d/2))
    large A 1 p P.κ w ≤ a * large A 0 0 P.κ (values k) * large A 0 0 P.κ (values l) ∧
    mixed A 1 P.κ w ≤ a * large A 0 0 P.κ (values k) * mixed A 0 P.κ (values l) := by
  intro w a
  obtain ⟨hs,hf,hm⟩ := R.both H hk hl hj ht n
  have hB : (cover P.L B).Nonempty := hk.1.1.1.image _
  have hB' : (cover P.L B').Nonempty := hl.1.1.1.image _
  let g₀ := ENNReal.ofReal ((2:ℝ)^(-d/2))
  have hfg (q : ℝ) (hq : q ≤ 10) :
      large A 1 q P.κ w ≤ g₀ * large A 1 11 P.κ w :=
    distance hB hB' hs hd hq (fun X => fieldNorm A.S.rg.h P.κ (w X))
      (fun X hx => by change w X = _ at hx; simp [hx,fieldNorm])
  have hsg : star A 1 0 w ≤ g₀ * star A 1 11 w :=
    distance hB hB' hs hd (by norm_num : (0:ℝ) ≤ 10) (fun X => zeroFieldNorm A.S.rg.t (w X))
      (fun X hx => by change w X = _ at hx; simp [hx,zeroFieldNorm])
  have hsc {x y z : ℝ≥0∞} (h : x ≤ ENNReal.ofReal (U.cost t)*y*z) :
      g₀*x ≤ a*y*z := by
    refine (mul_le_mul_of_nonneg_left h zero_le).trans_eq ?_
    rw [show a = ENNReal.ofReal (U.cost t) * g₀ from ENNReal.ofReal_mul (U.cost_pos t).le]
    ac_rfl
  refine ⟨(hfg p hp).trans (hsc hf),max_le (hsg.trans (hsc ((le_max_left _ _).trans hm))) ?_⟩
  refine (mul_le_mul_of_nonneg_left (hfg 0 (by norm_num)) zero_le).trans ?_
  rw [mul_left_comm]
  exact hsc ((le_max_right _ _).trans hm)

include R in
theorem Ready.estimate (hp : p ≤ 10) (t : ℝ) : MergeEstimate D P ε p t (U.cost t) := by
  intro A g m H n B B' k l hk hl _ j hj ht
  exact ⟨(R.both H hk hl hj.1 ht n).1,fun _ _ => R.distance_bound H hk hl hj.1 ht n hp⟩

end PairPlan

theorem merge_estimate {K K₂ J : ℝ} (L : LocalSteps D P K K₂ J) (h₂ : 0 < K₂) :
    ∀ p : ℝ, p ≤ 10 → ∃ C : ℝ → ℝ, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      0 < C t ∧ MergeEstimate D P ε p t (C t) := by
  obtain ⟨U,hU⟩ := PairPlan.choose L h₂
  exact fun _ hp => ⟨U.cost,hU.mono fun _ h t _ => ⟨U.cost_pos t,h.estimate hp t⟩⟩

theorem markInput {K K₂ J : ℝ} (L : LocalSteps D P K K₂ J) (h₂ : 0 < K₂) :
    MarkInput D P J :=
  ⟨local_source L h₂,L.shift,merge_estimate L h₂,L.projection⟩

end
end ConformalPhi4.Volume
