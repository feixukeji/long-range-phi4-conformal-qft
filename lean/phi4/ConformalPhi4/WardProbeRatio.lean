import ConformalPhi4.WardProbeUniform

/-! Cancellation of the common hole and uncovered weight. -/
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

def quotientPrice (D : DCutoff) (U : PairPlan P) (T M : ℝ) (r k : ℕ) (d : ℝ) :=
  d * (1 + 10 * (max 1 (max (D.supD []) (amplitudeBound D P M)))^4) *
    uniformPrice D U T M r k

lemma prediction_bound (A : D.Dynamics P ε) (hf : BoundedTest R M f) (n : ℕ) :
    |prediction A f n p| ≤ 10 * (max 1 (max (D.supD []) (amplitudeBound D P M)))^4 :=
  scalar_bound p (le_max_left _ _) ((missing_bound A).trans
    ((le_max_left _ _).trans (le_max_right _ _))) ((probe_small A hf n 0).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

lemma quotient_error {u v q z e : ℝ} (hd : 0 < d) (hfloor : 1 ≤ d*|v|)
    (hq : |q| ≤ a) (h₁ : |u - q*z| ≤ e) (h₂ : |v-z| ≤ e) :
    |u/v-q| ≤ d*(1+a)*e := by
  have hv : v ≠ 0 := by intro h; rw [h,abs_zero,mul_zero] at hfloor; linarith
  calc
    _ ≤ d*|v| * |u/v-q| := le_mul_of_one_le_left (abs_nonneg _) hfloor
    _ = d * |(u-q*z)-q*(v-z)| := by
      rw [mul_assoc,← abs_mul,mul_sub,mul_div_cancel₀ _ hv]
      congr 2; ring
    _ ≤ d * (e+a*e) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      refine (abs_sub _ _).trans (add_le_add h₁ ?_)
      rw [abs_mul]
      exact mul_le_mul hq h₂ (abs_nonneg _) ((abs_nonneg _).trans hq)
    _ = _ := by ring

def probeValue (F : Frame A g m C B) (X : Finset Blk) (n : ℕ) (f : Test) (p : Option Power) :=
  finalValue A g m n 1 (f ∘ euclid) (translate A (offset A n f) (F.fullProbe X n p))

include G hX hf hr hS hx hB hj hm in
theorem Context.quotient (n : ℕ) (hd : 0 < d)
    (hfloor : 1 ≤ d * |F.probeValue X n f none|) :
    |F.probeValue X n f p / F.probeValue X n f none - prediction A f n p| ≤
      quotientPrice D U T M r b₀ d * ε^(1/2:ℝ) := by
  have h₁ := G.region_prediction hX hf hr hS hx p hB hj hm n
  have h₂ := G.region_prediction hX hf hr hS hx none hB hj hm n
  rw [prediction,probeScalar,one_mul] at h₂
  unfold quotientPrice
  rw [mul_assoc _ (uniformPrice ..)]
  exact quotient_error hd hfloor (prediction_bound p A hf.bounded n) h₁ h₂

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
