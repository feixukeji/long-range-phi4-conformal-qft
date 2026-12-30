import ConformalPhi4.WardPointValues

/-! Both endpoints of a contact run, including the shift numerator
before division and the case of no integrations. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (S : ContactSetup F U T J K R M r f)
  (W : SourcePath F U T K M r n f) (V : PointPath A g m C B n y odd J b)
open SourcePath

include S in
theorem SourcePath.zero_field (i : ℕ) : AtZero A (W.w i) (W.e i) := by
  by_cases hi : i < r+1
  · obtain ⟨_,_,he,_,hw,_⟩ := W.early i hi
    rw [hw,he]
    exact F.early_zero S.ready S.test S.radius S.mass_le n i hi
  obtain ⟨u,_,_,hw,_,_,he,_⟩ := W.tail i (le_of_not_gt hi)
  rw [hw,he]
  exact late_zero u

include S in
lemma SourcePath.last_unit (l : ℕ) : Z F n l f l = 1 := by
  rw [Z,Nat.sub_self]; exact F.end_unit S.input S.cuts _ _

namespace PointPath
variable (hx : x.ofLp ∈ cube y.pos)

include S hx in
theorem connected (l : ℕ) :
    |V.pair W l l - W.src l l * V.vacuum F l l| ≤ K*b l*Abstract.reach P.L ‖x‖ l*W.e l := by
  have h₀ : V.vacuum F l l = readReal g m (n+l) (V.v l) := by
    rw [vacuum,Nat.sub_self]
    exact F.end_single S.endSmall S.limits (anchor_level P.L V.level l) _ _ _ (V.spare _)
  rw [pair,src,h₀,Nat.sub_self,pairRead,finalValue,Nat.add_zero,propagate]
  exact F.connected_zero S.endSmall S.limits V.level hx (SourcePath.zero_field S W l)
    S.last n l _ (V.bounded l)

include S in
theorem initial_pair (l : ℕ) :
    numerator A g m n l r f (V.v 0).val = V.pair W l 0 +
      finalValue A g m n l (f ∘ euclid) (firstJoin A g m n r f (V.v 0).val) := by
  have hv := S.early.shift n l r f S.test.compact (encloses_blocks S.radius S.test.1)
    y V.level (V.v 0).val
  rw [numerator,hv,pair,(W.early 0 (Nat.succ_pos _)).2.2.2.2.1]
  rfl

include S hx in
theorem shift (l : ℕ) (hv : Spare (V.v 0).val (b 0)) (hd : 1 ≤ K*|den A g m n l r f|) :
    let fee := K*b 0*Abstract.reach P.L ‖x‖ 0
    Abstract.Joined K σ ρ₀ 0 l fee fee
      (den A g m n l r f * response A g m n l r f (V.v 0).val -
        (W.c 0 * V.single F f l 0 + V.pair W l 0 - den A g m n l r f * V.vacuum F l 0)) := by
  intro fee
  have hn : den A g m n l r f ≠ 0 := by
    intro hz; rw [hz,abs_zero,mul_zero] at hd; linarith
  have he : den A g m n l r f * response A g m n l r f (V.v 0).val -
        (W.c 0 * V.single F f l 0 + V.pair W l 0 - den A g m n l r f * V.vacuum F l 0) =
      finalValue A g m n l (f ∘ euclid) (firstJoin A g m n r f (V.v 0).val) := by
    rw [response,initial_pair S W V,(W.early 0 (Nat.succ_pos _)).1,vacuum_zero S V,
      mul_sub,mul_div_cancel₀ _ hn]
    ring
  rw [he]
  exact F.shift_joined S.input S.cuts S.normalized S.room S.ready S.small S.total
    S.test S.radius S.mass_le S.initial hx V.level S.shift n l _ hv.1 hv.2

end PointPath
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
