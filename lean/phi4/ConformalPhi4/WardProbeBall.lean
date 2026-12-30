import ConformalPhi4.WardProbeLaw

/-! Localize the probe after fixing the tail allowance. The full
observable will be integrated over all of space, with the omitted
integral included in the identification error of the sample. -/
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

def onBall (l : ℕ) (u : R3 → ℝ) (x : R3) :=
  if ‖x‖ ≤ (l:ℝ) then u x else 0

def onTail (l : ℕ) (u : R3 → ℝ) (x : R3) :=
  if ‖x‖ ≤ (l:ℝ) then 0 else u x

lemma onBall_meas {u : R3 → ℝ} (hu : Measurable u) (l : ℕ) : Measurable (onBall l u) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) hu measurable_const

lemma onTail_int {u : R3 → ℝ} (hu : Integrable u) (l : ℕ) : Integrable (onTail l u) :=
  hu.indicator (measurableSet_le measurable_norm (measurable_const (a := (l:ℝ)))).compl |>.congr
    (Eventually.of_forall fun x => by simp [Set.indicator,onTail,← not_le,ite_not])

lemma integral_tail_zero {u : R3 → ℝ} (hu : Integrable u) :
    Tendsto (fun l => ∫ x, onTail l u x) atTop (𝓝 0) := by
  have h : Tendsto (fun l => ∫ x, onTail l u x) atTop (𝓝 (∫ _x : R3, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun l => (onTail_int hu l).aestronglyMeasurable) hu.norm (fun l => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · unfold onTail; split <;> simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with l hl
    exact (if_pos hl).symm
  simpa using h

lemma reach_integrable (P : Plan N) : Integrable (fun x : R3 => Abstract.reach P.L ‖x‖ 0) := by
  have h : 1 < reachScale P := by
    rw [reachScale,lt_div_iff₀ (Real.log_pos one_lt_two)]
    linarith [P.L1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simp_rw [reach_exp]
  exact Abstract.integrable_tail h

def window (F : Frame A g m C B) (r l : ℕ) (f : Test) (hf : HasCompactSupport f)
    (i n : ℕ) := onBall l (F.wickAt r f hf i n)

def localScale (D : DCutoff) (U : PairPlan P) (R M T : ℝ) (l : ℕ) :=
  wickScale P |nearPrice D U R M T (l+1)| 0 l

lemma localScale_big (D : DCutoff) (U : PairPlan P) (R M T : ℝ) (l : ℕ) :
    1 < localScale D U R M T l := wickScale_big ..

include G hr hS hm hD h law hl hlt in
theorem Context.window_wick :
    WickProbe ε (localScale D U R M T l) (missing A) (probeMean A f)
      (F.window r l f h.compact) := by
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hl' : R+2 ≤ (↑(l+1:ℕ) : ℝ) := by push_cast; linarith
  have h₁ (j : Power) (n : ℕ) (x : R3) (hx : (l:ℝ) ≤ ‖x‖) (hn : ¬ ‖x‖ ≤ (l:ℝ)) :
      onBall l (F.wickResponse r f h.compact j n) x -
        (column j).gaussian (missing A) (probeMean A f n x) = 0 := by
    rw [onBall,if_neg hn,probe_support A h.1 n (hl.trans hx)]
    cases j <;> simp [column,Column.gaussian]
  have h₂ (j : Power) (n : ℕ) (x : R3) :
      |onBall l (F.wickResponse r f h.compact j n) x -
        (column j).gaussian (missing A) (probeMean A f n x)| ≤
        |nearPrice D U R M T (l+1)| * ε^(1/2:ℝ) := by
    by_cases hx : ‖x‖ ≤ (l:ℝ)
    · rw [onBall,if_pos hx]
      exact (G.near_on hr hS hm hD h law hl' j n x (by push_cast; linarith)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    rw [h₁ j n x (le_of_not_ge hx) hx,abs_zero]
    positivity
  have h₃ (j : Power) (n : ℕ) (x : R3) := weight_half (P := P)
    (R := (l:ℝ)) (abs_nonneg _) le_rfl hε hε' (norm_nonneg x) (h₂ j n x) (fun hx => by
      have hp := P.L1
      rw [h₁ j n x (by linarith) (by linarith),abs_zero,zero_mul])
  exact ⟨h₃ .linear,h₃ .square,h₃ .fourth⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
