import ConformalPhi4.WardProbeAllowance

/-! Three simultaneous samples of the actual one-shell Wick
responses. Each reading uses the full spatial integral. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Wick FluctuationLaw
variable (hx : Δ₀ ∈ X) (p : Option Power)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
variable {b₀ : ℕ} (hB : X.card ≤ b₀) (hj : Located X (f ∘ euclid))
  (hm : mass (f ∘ euclid) ≤ T)
open MobileSource
variable (hD : MobileFloor A g m) (h : BoundedTest R M f)
open Abstract (Column WickProbe Sample)
variable (law : ProbeLaw A g m) (hl : R + P.L ≤ (l:ℝ))
  (hlt : R+2 ≤ (l:ℝ)) (c : Column)

structure Samples (F : Frame A g m C B) (r : ℕ) (f : Test) (hf : HasCompactSupport f)
    (a K : ℝ) where
  odd : Sample .odd ε (F.readProbe r f hf .odd) (a/4 + K*ε^(1/3:ℝ))
  quadratic : Sample .quadratic ε (F.readProbe r f hf .quadratic) (a/4 + K*ε^(1/3:ℝ))
  quartic : Sample .quartic ε (F.readProbe r f hf .quartic) (a/4 + 2*K*ε^(1/3:ℝ))

def ReadyToSample (D : DCutoff) (U : PairPlan P) (R M T a K ε : ℝ) (l : ℕ) :=
  CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε ∧
  ProbeRoom P D M (localScale D U R M T l) 1 a K 0 ε ∧
  ProbeRoom P D M (localScale D U R M T l) 1 a (2*K) 0 ε

theorem sample_eventually (H : Probe D P f R M a) (U : PairPlan P) (T K : ℝ) (l : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ReadyToSample D U R M T a K ε l := by
  exact (clean_eventually P U.src.CL U.src.cL U.src.er U.src.ratio_pos).and
    ((H.room one_pos (localScale D U R M T l) K 0).and
      (H.room one_pos (localScale D U R M T l) (2*K) 0))

def Context.three_samples (G : Context F U) (hD : MobileFloor A g m) (law : ProbeLaw A g m)
    (H : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
    (htail : Allowance D U C R M T a r l) (hp : ReadyToSample D U R M T a K ε l) :
    F.Samples r f H.test.compact a K :=
  ⟨G.actual_sample hD law H hr hm htail hp.1 .odd hp.2.1,
    G.actual_sample hD law H hr hm htail hp.1 .quadratic hp.2.1,
    G.actual_sample hD law H hr hm htail hp.1 .quartic hp.2.2⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
