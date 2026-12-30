import ConformalPhi4.WardContactEnds
import ConformalPhi4.WardContactLocal
import ConformalPhi4.Abstract.Interface

/-! Contact and Runs on the canonical model for moving marked
trajectories with a common envelope. -/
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

namespace PointPath

def twoUnits (F : Frame A g m C B) (n l : ℕ) (y : Blk) (f : Test) (i : ℕ) :=
  finalValue A g m (n+(i+1)) (l-(i+1)) (atSource A f (i+1))
    (contact A g m (n+(i+1)) {Δ₀} (unitMark A g m (n+(i+1)) {anchorAt P.L y (i+1)}))

def firstHole (F : Frame A g m C B) (f : Test) (l i : ℕ) :=
  finalValue A g m (n+(i+1)) (l-(i+1)) (atSource A f (i+1))
    (contact A g m (n+(i+1)) {Δ₀} (V.v (i+1)).val.val)

def secondHole (y : Blk) (l i : ℕ) :=
  finalValue A g m (n+(i+1)) (l-(i+1)) (atSource A f (i+1))
    (contact A g m (n+(i+1)) {anchorAt P.L y (i+1)} (W.w (i+1)))

def contactRun (S : ContactSetup F U T J K R M r f) (W : SourcePath F U T K M r n f)
    (V : PointPath A g m C B n y odd J b) (hx : x.ofLp ∈ cube y.pos) (l : ℕ)
    (hv : Spare (V.v 0).val (b 0)) (hd : 1 ≤ K*|den A g m n l r f|) :
    Abstract.Contact K σ ρ₀ P.L ‖x‖ odd l W.c W.b W.e b
      (response A g m n l r f (V.v 0).val) :=
  Abstract.Contact.of_steps V.sep V.α (Z F n l f) (W.src l) (V.pair W l)
    (V.single F f l) (V.vacuum F l) (den A g m n l r f)
    (twoUnits F n l y f) (V.firstHole F f l) (secondHole W y l)
    V.persists hd (SourcePath.denominator S W l) (absent S W V l) (no_source S V l)
    (shift S W V hx l hv hd) (step S W V hx) (SourcePath.last_unit S l)
    (end_value S V l) (connected S W V hx l)

include S in
theorem actual_contact (V : PointPath A g m C B n y odd J b) (hx : x.ofLp ∈ cube y.pos)
    (l : ℕ) (hv : Spare (V.v 0).val (b 0)) (hd : 1 ≤ K*|den A g m n l r f|) :
    ∃ c B' e : ℕ → ℝ, Abstract.Source K σ ρ₀ c B' e ∧ |c 0| + B' 0 ≤ K ∧
      Nonempty (Abstract.Contact K σ ρ₀ P.L ‖x‖ odd l c B' e b
        (response A g m n l r f (V.v 0).val)) := by
  obtain ⟨W⟩ := S.path n
  exact ⟨W.c,W.b,W.e,W.source,W.start,⟨contactRun S W V hx l hv hd⟩⟩

end PointPath

include S in
theorem runs_of_paths (odd : Bool) (orbit : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hd : ∀ n l, 1 ≤ K*|den A g m n l r f|) (Y : ℕ → ℕ → R3 → ℝ)
    (hp : ∀ n (x : R3), ∃ y : Blk, x.ofLp ∈ cube y.pos ∧
      ∃ V : PointPath A g m C B n y odd J (fun i => H * orbit (n+i)),
        Spare (V.v 0).val (H*orbit n) ∧
        ∀ l, Y n l x = response A g m n l r f (V.v 0).val) :
    Abstract.Runs P.L (scalingDimension ε) odd orbit Y := by
  refine ⟨K,H,S.budget,hH,fun n l x => ?_⟩
  obtain ⟨y,hx,V,hv,hY⟩ := hp n x
  rw [hY l]
  exact PointPath.actual_contact S V hx l hv (hd n l)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
