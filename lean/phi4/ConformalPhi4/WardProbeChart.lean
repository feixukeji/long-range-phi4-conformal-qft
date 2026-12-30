import ConformalPhi4.WardProbeLinear

/-! Linear probes of the actual odd and even coordinate charts.
The constant is fixed by the test and plan before choosing epsilon. -/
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
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)
open Abstract (Sample Column)
variable (lin : LinearRead A g m) (law : ProbeLaw A g m) (p : Column)
    (b : TestBox f)
local notation "X₁" => A.Center (-1)
local notation "X₂" => A.Center 1

def oddLift (F : Frame A g m C B) (n : ℕ) : ℝ × X₁ →ₗ[ℝ] A.RealV :=
  (F.readOdd n).codRestrict (A.realSpace Δ₀) fun z =>
    ((physical_iff _).mp (F.readOdd_mem n z)).1

def evenLift (F : Frame A g m C B) (n : ℕ) : ℝ × ℝ × X₂ →ₗ[ℝ] A.RealV :=
  (F.readEven n).codRestrict (A.realSpace Δ₀) fun z =>
    ((physical_iff _).mp (F.readEven_mem n z)).1

lemma odd_lead (F : Frame A g m C B) (n : ℕ) :
    F.oddLift n (1,0) = F.wickVector .linear n := by
  apply Subtype.ext
  change F.readOdd n (1,0) = F.vectorAt n .linear
  simp [readOdd_apply]

lemma even_lead (F : Frame A g m C B) (n : ℕ) :
    F.evenLift n (1,0,0) = F.wickVector .square n := by
  apply Subtype.ext
  change F.readEven n (1,0,0) = F.vectorAt n .square
  simp [readEven_apply]

lemma fourth_lead (F : Frame A g m C B) (n : ℕ) :
    F.evenLift n (0,1,0) = F.wickVector .fourth n := by
  apply Subtype.ext
  change F.readEven n (0,1,0) = F.vectorAt n .fourth
  simp [readEven_apply]

def chartPrice (D : DCutoff) (U : PairPlan P) (C : ℝ) (f : Test) :=
  if hf : HasCompactSupport f then
    costProbe D U C (chooseBox f hf) * max (oddReadPrice P) (evenReadPrice P)
  else 0

lemma chartPrice_nn (D : DCutoff) (U : PairPlan P) (hC : 0 < C) (f : Test) :
    0 ≤ chartPrice D U C f := by
  unfold chartPrice
  split
  · exact mul_nonneg (costProbe_nn D U hC _) ((add_nonneg (readPrice_pos P .linear).le
      zero_le_one).trans (le_max_left _ _))
  exact le_rfl

def Context.oddProbe (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
    (law : ProbeLaw A g m) (f : Test) (hf : HasCompactSupport f) (n : ℕ) : ℝ × X₁ →ₗ[ℝ] ℝ :=
  (G.integratedProbe floor lin law .odd (chooseBox f hf) n).comp (F.oddLift n)

def Context.evenProbe (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
    (law : ProbeLaw A g m) (f : Test) (hf : HasCompactSupport f) (n : ℕ) : ℝ × ℝ × X₂ →ₗ[ℝ] ℝ :=
  (G.integratedProbe floor lin law .quadratic (chooseBox f hf) n).comp (F.evenLift n)

variable (hf : HasCompactSupport f)
include G floor law lin in
lemma Context.oddProbe_cost (n : ℕ) (v : ℝ × X₁) :
    letI := A.centerAdd (-1)
    |G.oddProbe floor lin law f hf n v| ≤ chartPrice D U C f * ‖v‖ := by
  letI := A.centerAdd (-1)
  rw [chartPrice,dif_pos hf,mul_assoc]
  exact (G.integrated_bound floor lin law .odd (chooseBox f hf) n (F.oddLift n v)).trans
    (mul_le_mul_of_nonneg_left ((F.read_odd_cost n v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))) (costProbe_nn D U G.cp _))

include G floor law lin in
lemma Context.evenProbe_cost (n : ℕ) (v : ℝ × ℝ × X₂) :
    letI := A.centerAdd 1
    |G.evenProbe floor lin law f hf n v| ≤ chartPrice D U C f * ‖v‖ := by
  letI := A.centerAdd 1
  rw [chartPrice,dif_pos hf,mul_assoc]
  exact (G.integrated_bound floor lin law .quadratic (chooseBox f hf) n (F.evenLift n v)).trans
    (mul_le_mul_of_nonneg_left ((F.read_even_cost n v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))) (costProbe_nn D U G.cp _))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
