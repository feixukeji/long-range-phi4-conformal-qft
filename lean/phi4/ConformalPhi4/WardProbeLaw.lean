import ConformalPhi4.WardProbeNear

/-! The two consequences of the finite volume representation used in
calibration. The source can be enclosed by any sufficiently large box. -/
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

structure ProbeLaw (A : D.Dynamics P ε) (g m : ℝ) : Prop where
  measurable : ∀ {R M : ℝ} {f : Test} {r : ℕ} (h : BoundedTest R M f), R+2 ≤ (r:ℝ) →
    ∀ (n : ℕ) (v : A.RealV), Measurable (fun x =>
      reading A g m n 1 r (-x) (recenter f h.compact x) v)
  independent : ∀ {R M : ℝ} {f : Test} {r l : ℕ} (h : BoundedTest R M f), R+2 ≤ (r:ℝ) →
    R+2 ≤ (l:ℝ) → ∀ (n : ℕ) (v : A.RealV) (x : R3),
      reading A g m n 1 r (-x) (recenter f h.compact x) v =
        reading A g m n 1 l (-x) (recenter f h.compact x) v

variable (law : ProbeLaw A g m)

include law h hr F in
lemma measurable_response (n : ℕ) (j : Power) :
    Measurable (F.wickResponse r f h.compact j n) :=
  law.measurable h hr n (F.wickVector j n)

include law h hr F in
lemma measurable_wick (n : ℕ) (i : ℕ) :
    Measurable (F.wickAt r f h.compact i n) := by
  unfold wickAt
  split_ifs
  all_goals first | exact measurable_response (F := F) hr h law n _ | exact measurable_const

include G law h hr hm hS hD in
theorem Context.near_on (hl : R+2 ≤ (l:ℝ)) (j : Power) (n : ℕ) (x : R3)
    (hx : ‖x‖+1 ≤ (l:ℝ)) :
    |F.wickResponse r f h.compact j n x - (column j).gaussian (missing A) (probeMean A f n x)| ≤
      nearPrice D U R M T l * ε^(1/2:ℝ) := by
  have he : F.wickResponse r f h.compact j n x = F.wickResponse l f h.compact j n x :=
    law.independent h hr hl n _ x
  rw [he]
  exact G.near hl hS hm hD h j n x (box_center hx le_rfl)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
