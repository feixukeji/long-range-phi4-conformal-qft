import ConformalPhi4.WardProbeSpatial
import ConformalPhi4.WardProbeSample

/-! Convert the uniform order-one-half error and the spatial
response bound to the order-one-quarter calibration estimate. -/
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

def wickAt (F : Frame A g m C B) (r : ℕ) (f : Test) (hf : HasCompactSupport f)
    (i : ℕ) (n : ℕ) (x : R3) :=
  if i = 1 then F.wickResponse r f hf .linear n x else
  if i = 2 then F.wickResponse r f hf .square n x else
  if i = 4 then F.wickResponse r f hf .fourth n x else 0

def halfError (F : Frame A g m C B) (r : ℕ) (f : Test) (hf : HasCompactSupport f) (E : ℝ) :=
  ∀ j n x, |F.wickResponse r f hf j n x -
    (column j).gaussian (missing A) (probeMean A f n x)| ≤ E*ε^(1/2:ℝ)

def reachScale (P : Plan N) := 8*(P.L:ℝ)/Real.log 2

lemma reachScale_pos (P : Plan N) : 0 < reachScale P :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans P.L1)) (Real.log_pos one_lt_two)

lemma reach_exp (P : Plan N) (x : R3) :
    Abstract.reach P.L ‖x‖ 0 = Real.exp (-‖x‖/reachScale P) := by
  rw [Abstract.reach,pow_zero,div_one,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),reachScale]
  have hp := zero_lt_one.trans P.L1
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  congr 1; field_simp

lemma interpolate {z E c s D : ℝ} (hn : 0 ≤ ε) (hE : 0 ≤ E) (hc : 0 ≤ c) (hs : 0 < s)
    (hD : 2*s ≤ D) (hD' : E*c ≤ D^2) (hx : 0 ≤ a)
    (h₁ : |z| ≤ E*ε^(1/2:ℝ)) (h₂ : |z| ≤ c*Real.exp (-a/s)) :
    |z| ≤ D*ε^(1/4:ℝ)*Real.exp (-a/D) := by
  have hp : 0 < D := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq |z|]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hn,← Real.exp_nat_mul]
  have he : (1/4:ℝ)*(↑(2:ℕ):ℝ) = 1/2 := by norm_num
  rw [he]
  have ht : -a / s ≤ (↑(2:ℕ):ℝ) * (-a / D) := by
    push_cast; field_simp; nlinarith
  calc
    _ = E*c * ε^(1/2:ℝ) * Real.exp (-a/s) := by ring
    _ ≤ _ := by gcongr

def wickCap (P : Plan N) :=
  max (2*readPrice P .linear) (max (2*readPrice P .square) (2*readPrice P .fourth))

lemma wickCap_le (P : Plan N) (p : Wick.Power) : 2*readPrice P p ≤ wickCap P := by
  unfold wickCap
  cases p
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def wickScale (P : Plan N) (E Z R : ℝ) :=
  max 2 (max (2*reachScale P) (max (E*Z) (E * Real.exp ((R+P.L)/reachScale P))))

lemma wickScale_big (P : Plan N) (E Z R : ℝ) : 1 < wickScale P E Z R :=
  one_lt_two.trans_le (le_max_left _ _)

lemma weight_half {z E Z : ℝ} (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hx : 0 ≤ a)
    (h₁ : |z| ≤ E*ε^(1/2:ℝ))
    (h₂ : R + P.L ≤ a → |z| ≤ Z*Real.exp (-a/reachScale P)) :
    |z| ≤ wickScale P E Z R * ε^(1/4:ℝ) * Real.exp (-a/wickScale P E Z R) := by
  let W := wickScale P E Z R
  have hw : 1 < W := wickScale_big _ _ _ _
  have hq : 0 < W := zero_lt_one.trans hw
  have hs := reachScale_pos P
  have hl : 2*reachScale P ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  rcases le_total (R+P.L) a with h|h
  · have h₀ : E*Z ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact interpolate hε.le hE hZ hs hl (h₀.trans (by nlinarith)) hx h₁ (h₂ h)
  have h₀ : E * Real.exp ((R+P.L)/reachScale P) ≤ W :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : a/W ≤ (R+P.L)/reachScale P :=
    (div_le_div_of_nonneg_right h hq.le).trans (div_le_div_of_nonneg_left (hx.trans h) hs (by linarith))
  have h₄ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) hE).trans h₀
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul h₄ (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num)) (by positivity) hq.le

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
