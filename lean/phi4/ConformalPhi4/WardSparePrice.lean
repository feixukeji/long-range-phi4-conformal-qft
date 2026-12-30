import ConformalPhi4.WardSpareRest

/-! Absorbing the exact scalar estimate into one distance-independent
coefficient for the residual. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
variable (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (Q : Change F k j (sourceBound U.src T))

def residualPrice (P : Plan N) (C a J T : ℝ) :=
  2*C + 2*scalarPrice P*a + a + runPrice P J T

lemma residualPrice_pos (hC : 0 < C) (ha : 0 ≤ a) (J T : ℝ) :
    0 < residualPrice P C a J T := by
  have h₁ := scalarPrice_pos P
  have h₂ := zero_lt_one.trans_le (price_one P J T)
  unfold residualPrice; positivity

lemma charge_arithmetic {J t s c : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (hs' : 0 ≤ s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ T*s) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hd : |d| ≤ 2*scalarPrice P*b) :
    let W := residualPrice P C a J T
    2*C*b + |d| * a + J*t*(|c| * unitCap P+b) ≤ W*b + W*(s*|c|) ∧
    2*C*e + |d| * a + (J*t*b + J*t^2*(|c| * unitCap P)) ≤
      W*|d| + W*e + W*(s*b) + W*(s^2*|c|) := by
  intro W
  let H := runPrice P J T
  have hp : 0 ≤ H := zero_le_one.trans (price_one P J T)
  have hc := scalarPrice_pos P
  have hw : 0 ≤ W := (residualPrice_pos hC ha J T).le
  have h₁ : H ≤ W := le_add_of_nonneg_left (by positivity)
  have h₂ : a ≤ W := by unfold W residualPrice; change _ ≤ _ + H; linarith [show 0 ≤ 2*scalarPrice P*a by positivity]
  have h₃ : 2*C ≤ W := by unfold W residualPrice; change _ ≤ _ + H; linarith [show 0 ≤ 2*scalarPrice P*a by positivity]
  have h₄ : J*T*unitCap P ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h₅ : J*T^2*unitCap P ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hx,hy⟩ := numeric_change (P := P) (a := c) hJ hT ht hs' ht' hb h₄ h₅
  constructor
  · have hq : H*s*b ≤ H*b :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hs₁) hb
    have hr := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hs' (abs_nonneg c))
    have ht₀ : W = 2*C + 2*scalarPrice P*a + a + H := rfl
    rw [ht₀] at hr ⊢
    linarith only [mul_le_mul_of_nonneg_right hd ha,hx,hq,hr,mul_nonneg ha hb]
  · have h := hy.trans (mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ s*b+s^2*|c| by positivity))
    linarith only [h,mul_le_mul_of_nonneg_right h₂ (abs_nonneg d),mul_le_mul_of_nonneg_right h₃ he]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
