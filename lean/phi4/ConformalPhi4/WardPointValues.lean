import ConformalPhi4.WardContactSource

/-! Canonical normalized response, denominator and terminal quantities
associated with a projected moving insertion. -/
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

def numerator (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (f : Test) (v : A.V y) :=
  let j := f ∘ euclid
  (pairRead A g m n l j (seed A g m n r f) (translate A (offset A n f) v.val)).re +
    finalValue A g m n l j (firstJoin A g m n r f v)

def response (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (f : Test) (v : A.V y) :=
  numerator A g m n l r f v / SourcePath.den A g m n l r f - finalValue A g m n l 0 v.val

namespace PointPath

def sep (V : PointPath A g m C B n y odd J b) (i : ℕ) := ¬ Tch P.L Δ₀ (anchorAt P.L y i)

include V in
lemma persists (i : ℕ) (hi : ¬V.sep i) : ¬ V.sep (i+1) := by
  have h₀ : Tch P.L Δ₀ (anchorAt P.L y i) := not_not.mp hi
  have h₁ := anchor_touch P.odd (show Δ₀.lev = _ from (anchor_level P.L V.level i).symm) h₀
  rw [parent_origin P] at h₁
  exact not_not.mpr h₁

def single (F : Frame A g m C B) (f : Test) (l i : ℕ) :=
  F.singleValue (n+i) (l-i) (atSource A f i) (V.v i)

def vacuum (F : Frame A g m C B) (l i : ℕ) :=
  F.singleValue (n+i) (l-i) 0 (V.v i)

def pair (l i : ℕ) :=
  (pairRead A g m (n+i) (l-i) (atSource A f i) (W.w i) (V.v i).val.val).re

include S in
theorem no_source (l i : ℕ) (hi : i < l) :
    V.vacuum F l i = V.α i + V.vacuum F l (i+1) := by
  obtain ⟨_,_,ops⟩ := S.ops
  rw [vacuum,vacuum,show l-i = l-(i+1)+1 by omega,← Nat.add_assoc n i 1]
  exact F.unsubtracted S.input S.normalized S.ready S.small ops S.endSmall S.limits
    (anchor_level P.L V.level i) (V.E i) S.units (l-(i+1)) _ _ _ (V.spare _) (V.image _) S.spare

include S in
theorem vacuum_zero (l : ℕ) :
    V.vacuum F l 0 = finalValue A g m n l 0 (V.v 0).val.val := by
  obtain ⟨_,_,ops⟩ := S.ops
  exact F.no_source ops S.endSmall S.limits V.level S.units n l
    (V.v 0) (V.spare 0) S.cp S.step

include S in
theorem end_value (l : ℕ) : V.single F f l l = V.vacuum F l l := by
  have hv := F.end_single S.endSmall S.limits (anchor_level P.L V.level l) (n+l)
  rw [single,vacuum,Nat.sub_self,hv _ (V.v l) (V.spare l),hv _ (V.v l) (V.spare l)]

include S in
theorem absent (l i : ℕ) (hi : ¬V.sep i) : V.pair W l i = 0 := by
  have ht : Tch P.L Δ₀ (anchorAt P.L y i) := not_not.mp hi
  have hy := anchor_level P.L V.level i
  by_cases he : i < r+1
  · obtain ⟨_,⟨u,hu,hv⟩,_⟩ := F.prefix_input S.ready S.test S.radius S.mass_le n i he
    rw [pair,(W.early i he).2.2.2.2.1,← hu,S.early.touch _ _ _ _ (S.located i) u hv
      _ (central_block P r i) _ hy ht,Complex.zero_re]
  obtain ⟨u,_,_,hw,_⟩ := W.tail i (le_of_not_gt he)
  rw [pair,hw]
  exact S.units.touch _ _ _ (S.center (le_of_not_gt he)) _ hy ht u (V.v i)

end PointPath
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
