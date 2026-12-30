import ConformalPhi4.WardProbeBall

/-! The quantity sampled is the integral over the whole of physical
space. Control its tail before the epsilon threshold is chosen. -/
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

def readIntegrand (F : Frame A g m C B) (r : ℕ) (f : Test) (h : HasCompactSupport f)
    (c : Column) (n : ℕ) (x : R3) :=
  c.weight (probeMean A f n x) * F.wickAt r f h c.index n x

def readProbe (F : Frame A g m C B) (r : ℕ) (f : Test) (h : HasCompactSupport f)
    (c : Column) (n : ℕ) := ∫ x, F.readIntegrand r f h c n x

def responseMajorant (D : DCutoff) (U : PairPlan P) (C R M T : ℝ) (r : ℕ) (x : R3) :=
  testWeight P D M * (responsePrice D U C R M T r * wickCap P) * Abstract.reach P.L ‖x‖ 0

lemma majorant_int (D : DCutoff) (U : PairPlan P) (C R M T : ℝ) (r : ℕ) :
    Integrable (responseMajorant D U C R M T r) := (reach_integrable P).const_mul _

include G hr hm hD h in
lemma Context.majorize (n : ℕ) (x : R3) :
    ‖F.readIntegrand r f h.compact c n x‖ ≤ responseMajorant D U C R M T r x := by
  have hp := responsePrice_pos D U G.cp R h.2.1 T r
  have hq : 0 ≤ Abstract.reach P.L ‖x‖ 0 := by unfold Abstract.reach; positivity
  have hh (j : Power) := (G.wick_spatial hD h hr hm j n x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wickCap_le P j) hp.le) hq)
  rw [readIntegrand,Real.norm_eq_abs,abs_mul,responseMajorant,mul_assoc (testWeight ..)]
  refine mul_le_mul (probe_weight h c n x) ?_ (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))
  cases c
  · exact hh .linear
  · exact hh .square
  · exact hh .fourth

include G hr hm hD h law in
theorem Context.integrable_response (n : ℕ) :
    Integrable (F.readIntegrand r f h.compact c n) := by
  refine (majorant_int D U C R M T r).mono' ?_ (Eventually.of_forall
    (G.majorize hr hm hD h c n))
  exact ((weight_cont c n).measurable.mul
    (measurable_wick (F := F) hr h law n c.index)).aestronglyMeasurable

include G hr hm hD h law in
theorem Context.response_tail (l n : ℕ) :
    |F.readProbe r f h.compact c n -
      ∫ x, c.weight (probeMean A f n x) * F.window r l f h.compact c.index n x| ≤
      ∫ x, onTail l (responseMajorant D U C R M T r) x := by
  let u := F.readIntegrand r f h.compact c n
  have hi : Integrable u := G.integrable_response hr hm hD h law c n
  have h₁ : (fun x => c.weight (probeMean A f n x) * F.window r l f h.compact c.index n x) =
      fun x => u x - onTail l u x := by
    funext x
    unfold window onBall onTail
    split <;> simp [u,readIntegrand]
  rw [h₁,integral_sub hi (onTail_int hi l)]
  change |(∫ x, u x) - ((∫ x, u x) - _)| ≤ _
  rw [sub_sub_cancel,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (onTail_int (majorant_int ..) l)
    (Eventually.of_forall fun x => ?_)
  unfold onTail
  split
  · simp
  exact G.majorize hr hm hD h c n x

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
