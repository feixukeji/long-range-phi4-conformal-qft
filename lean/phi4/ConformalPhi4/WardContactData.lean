import ConformalPhi4.WardPrefixPieces
import ConformalPhi4.WardLawChange
import ConformalPhi4.WardShiftJoined
import ConformalPhi4.WardFreeRead
import ConformalPhi4.WardContactSteps

/-! Data of the projected source and the moving insertion. The only
norm assumptions on the latter are at individual input scales. -/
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

structure PointPath (A : D.Dynamics P ε) (g m C B : ℝ) (n : ℕ) (y : Blk)
    (odd : Bool) (J : ℝ) (b : ℕ → ℝ) where
  level : y.lev = 0
  v : ∀ i, RealAt A (anchorAt P.L y i)
  α : ℕ → ℝ
  E : ∀ i, Operators A g m C B (n+i) (anchorAt P.L y i)
  parity : ∀ i, Parity A (PairPlan.sign odd) (v i).val.val
  bounded : ∀ i, Anchored.size (v i).val ≤ b i
  spare : ∀ i, Spare (v i).val (J*b i)
  scalar : ∀ i, |α i| ≤ J*b i
  odd_zero : ∀ i, odd → α i = 0
  image : ∀ i, ((E i).free (v i).val).val =
    (v (i+1)).val.val + α i • unitMark A g m (n+i+1) {anchorAt P.L y (i+1)}

structure ContactSetup (F : Frame A g m C B) (U : PairPlan P) (T J K R M : ℝ) (r : ℕ) (f : Test) : Prop where
  input : EndPoint.Input A g m
  cuts : Cuts A g m
  normalized : Normalized A g m
  room : Room P B ε
  ready : U.Ready D ε
  small : U.src.Small ε
  ops : ∃ K₀ K₂, LinearSteps A g m K₀ K₂ C B
  endSmall : EndPoint.Small P ε
  limits : Limits A g m
  units : F.UnitLaws
  early : PrefixLaws A g m
  cp : 0 < C
  step : D.MarkedBound P 10 ε C
  scalar : SmallScalar P B ε
  spare : D.BulkSpare P 10 ε
  test : BoundedTest R M f
  radius : R+2 ≤ (r:ℝ)
  total : 0 ≤ T
  mass_le : mass (f ∘ euclid) ≤ T
  price : 0 ≤ J
  initial : initialBudget D U M T r ≤ K
  extra : (P.L:ℝ)^(r+2) ≤ K
  shift : prefixPrice D U M T r * reachPrice r ≤ K
  first : shortPrice U T J r ≤ K
  late : contactPrice U C J (Spare.unitPrice P) T * reachPrice r ≤ K
  last : 4*reachPrice r ≤ K

def atSource (A : D.Dynamics P ε) (f : Test) (i : ℕ) :=
  sourceAt P.L (scalingDimension ε) (f ∘ euclid) i

structure SourcePath (F : Frame A g m C B) (U : PairPlan P) (T K M : ℝ) (r n : ℕ) (f : Test) where
  c : ℕ → ℝ
  b : ℕ → ℝ
  e : ℕ → ℝ
  w : ℕ → Data A
  source : Abstract.Source K (Abstract.shell P.L (scalingDimension ε))
    (Abstract.rate P.L (scalingDimension ε)) c b e
  start : |c 0| + b 0 ≤ K
  early : ∀ i < r+1, c i = 0 ∧ b i = prefixPrice D U M T r ∧ e i = prefixPrice D U M T r ∧
    c (i+1) = 0 ∧ w i = Initial.run A g m n r f i ∧ w (i+1) = Initial.run A g m n r f (i+1)
  tail : ∀ i ≥ r+1,
    ∃ u u' : A.RealV, ∃ Q : Change F (n+i) (atSource A f i) (sourceBound U.src T),
      w i = u.val.val ∧ w (i+1) = u'.val.val ∧
      b i = Anchored.size u.val ∧ e i = Anchored.size (A.realEven u).val ∧
      c (i+1)-c i = F.scalarR (n+i) u ∧
      u' = F.residualStep Q (c i) (c (i+1)-c i) (F.unitR (n+i)) (F.unitR (n+i+1)) u

variable {F} (S : ContactSetup F U T J K R M r f)
include S in
lemma ContactSetup.cost : runPrice P (sourceBound U.src T) T ≤ K :=
  (le_max_left _ _).trans S.initial

include S in
lemma ContactSetup.budget : Abstract.Budget K σ ρ₀ :=
  Frame.budget A ((price_one _ _ _).trans S.cost)

include S in
lemma ContactSetup.source_mass (i : ℕ) : mass (atSource A f i) ≤ T * σ^i := by
  rw [atSource,sourceAt_mass P.odd.pos,mul_comm]
  exact mul_le_mul_of_nonneg_right S.mass_le (pow_nonneg (shell_bounds A).1.le _)

include S in
lemma ContactSetup.located (i : ℕ) : Located (regionAt P.L (blocks r) i) (atSource A f i) :=
  located_iterate ((encloses_blocks S.radius S.test.1).located S.test.compact) P.odd _ _

include S in
lemma ContactSetup.center {i : ℕ} (hi : r+1 ≤ i) : Located {Δ₀} (atSource A f i) := by
  have hj := S.located i
  rwa [centered P (show r ≤ i by omega)] at hj

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
