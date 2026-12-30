import ConformalPhi4.WardContactConstruct

/-! The common budget for the two contact regimes. The denominator
bound is the same Jensen estimate used in the volume limit. -/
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

def floorPrice (D : DCutoff) (R M : ℝ) :=
  let t := (volume.real (Metric.closedBall (0:R3) R)) * M
  Real.exp ((t * (D.supD [] * t) + t * (D.massD [] * M))/2)

def Floor (A : D.Dynamics P ε) (g m : ℝ) :=
  ∀ {R M : ℝ} {r : ℕ} {f : Test}, BoundedTest R M f → R+2 ≤ (r:ℝ) →
    ∀ n l, 1 ≤ floorPrice D R M * |SourcePath.den A g m n l r f|

structure Comparison (A : D.Dynamics P ε) (g m C B : ℝ) (F : Frame A g m C B) : Prop where
  input : EndPoint.Input A g m
  normalized : Normalized A g m
  limits : Limits A g m
  units : UnitLaws F
  early : PrefixLaws A g m
  lower : Floor A g m

structure Context (F : Frame A g m C B) (U : PairPlan P) : Prop where
  links : Comparison A g m C B F
  cuts : Cuts A g m
  room : Room P B ε
  ready : U.Ready D ε
  small : U.src.Small ε
  ops : ∃ K₀ K₂, LinearSteps A g m K₀ K₂ C B
  endSmall : EndPoint.Small P ε
  cp : 0 < C
  step : D.MarkedBound P 10 ε C
  scalar : SmallScalar P B ε
  spare : D.BulkSpare P 10 ε

def contactBudget (D : DCutoff) (U : PairPlan P) (C J R M T : ℝ) (r : ℕ) :=
  max (initialBudget D U M T r) (max ((P.L:ℝ)^(r+2))
    (max (prefixPrice D U M T r * reachPrice r)
      (max (shortPrice U T J r)
        (max (contactPrice U C J (Spare.unitPrice P) T * reachPrice r)
          (max (4*reachPrice r) (floorPrice D R M))))))

variable (G : Context F U) (hJ : 0 ≤ J) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))

include G hJ hf hr in
theorem Context.setup (hT : 0 ≤ T) (ht : mass (f ∘ euclid) ≤ T)
    (hk : contactBudget D U C J R M T r ≤ K) :
    ContactSetup F U T J K R M r f ∧ ∀ n l, 1 ≤ K * |SourcePath.den A g m n l r f| := by
  unfold contactBudget at hk
  simp only [max_le_iff] at hk
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hk
  exact ⟨⟨G.links.input,G.cuts,G.links.normalized,G.room,G.ready,G.small,G.ops,G.endSmall,
    G.links.limits,G.links.units,G.links.early,G.cp,G.step,G.scalar,G.spare,hf,hr,hT,ht,hJ,
    h₁,h₂,h₃,h₄,h₅,h₆⟩,fun n l => (G.links.lower hf hr n l).trans
      (mul_le_mul_of_nonneg_right h₇ (abs_nonneg _))⟩

include G hJ hf hr in
theorem Context.runs (odd : Bool) (orbit : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (Y : ℕ → ℕ → R3 → ℝ)
    (hp : ∀ n (x : R3), ∃ y : Blk, x.ofLp ∈ cube y.pos ∧
      ∃ V : PointPath A g m C B n y odd J (fun i => H * orbit (n+i)),
        Spare (V.v 0).val (H*orbit n) ∧
        ∀ l, Y n l x = response A g m n l r f (V.v 0).val) :
    Abstract.Runs P.L (scalingDimension ε) odd orbit Y := by
  let T := mass (f ∘ euclid)
  have ht : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨S,hD⟩ := G.setup hJ hf hr ht le_rfl
    (le_rfl : contactBudget D U C J R M T r ≤ _)
  exact runs_of_paths S odd orbit hH hD Y hp

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
