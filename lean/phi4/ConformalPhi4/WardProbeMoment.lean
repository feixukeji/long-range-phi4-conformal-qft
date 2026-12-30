import ConformalPhi4.WardProbeDensity

/-! The eighth moment used to discard the potential on an external
field. Only the doubled local estimates enter. -/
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
open Joint

def floorRadius (D : DCutoff) (N : NoiseBasis ρ) (M : ℝ) := 1 + N.K₁ + jetRadius D M

def polyRadius (A : D.Dynamics P ε) (M : ℝ) (X : Finset Blk) (ζ : Sm) :=
  2 * max (floorRadius D N M) (directionNorm A.S.rg.σ A.S.rg.hσ X
    (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ))

def momentPrice (D : DCutoff) (U : PairPlan P) (M : ℝ) :=
  2^8 * (floorRadius D N M ^ 8 + U.src.K₂ * (P.κ' * (P.L:ℝ)^(-2:ℝ))^(-4:ℝ))

lemma momentPrice_pos (D : DCutoff) (U : PairPlan P) (M : ℝ) : 0 < momentPrice D U M := by
  have := P.κ'p
  have := zero_lt_one.trans P.L1
  have := U.src.kp
  unfold momentPrice; positivity

include hf in
theorem poly_radius (A : D.Dynamics P ε) (n : ℕ) (X : Finset Blk) (ζ : Sm) :
    1 ≤ polyRadius A M X ζ ∧ N.K₁ ≤ polyRadius A M X ζ ∧
    directionNorm A.S.rg.σ A.S.rg.hσ X (shifted A X n f ζ) ≤ polyRadius A M X ζ := by
  let z := restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ
  let d := directionNorm A.S.rg.σ A.S.rg.hσ X
  have h₁ := le_max_left (floorRadius D N M) (d z)
  have h₂ := le_max_right (floorRadius D N M) (d z)
  have hp := jetRadius_pos D hf.2.1
  have hk := N.kp
  unfold floorRadius at h₁
  change 1 ≤ 2*max _ (d z) ∧ N.K₁ ≤ 2*max _ (d z) ∧ d _ ≤ 2*max _ (d z)
  refine ⟨by unfold floorRadius; linarith,by unfold floorRadius; linarith,?_⟩
  have h := (map_add_le_add d z _).trans (add_le_add le_rfl (offset_directions A hf n X))
  refine h.trans ?_
  unfold floorRadius at *
  linarith

def envelope (A : D.Dynamics P ε) (X : Finset Blk) (ζ : Sm) :=
  jointReg (2*P.κ) (fluctuationStrength P.L ε P.κ')
    (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) 0

include G hX in
theorem Context.eighth (M : ℝ) (ζ : Sm) :
    polyRadius A M X ζ ^ 8 ≤ momentPrice D U M * envelope A X ζ := by
  obtain ⟨_,Q⟩ := (G.ready.source.orbit A).1
  let a := fluctuationStrength P.L ε P.κ'
  let z := restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ
  let d := directionNorm A.S.rg.σ A.S.rg.hσ X z
  have h₀ : 0 < P.κ' * (P.L:ℝ)^(-2:ℝ) := by
    have := P.κ'p; have := zero_lt_one.trans P.L1; positivity
  have ha : P.κ' * (P.L:ℝ)^(-2:ℝ) ≤ a :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le P.L1.le
      (by linarith [A.S.small.range.2])) P.κ'p.le
  have hr : 1 ≤ largeReg (2*P.κ) z := Real.one_le_exp
    (mul_nonneg (by linarith [P.κp]) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
  have he : 1 ≤ fluctReg (2*P.κ) a z :=
    one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp
      (mul_nonneg (h₀.le.trans ha) (sum_nonneg fun _ _ => sq_nonneg _)))
  have he' : fluctReg (2*P.κ) a z ≤ envelope A X ζ := by
    rw [envelope,jointReg,zero_reg,add_zero,mul_one]
    exact le_mul_of_one_le_left (zero_le_one.trans he) hr
  have hm := Q.pointwiseFluctuation X 0 hX.2 z 8 (by norm_num)
  rw [show -(↑(8:ℕ):ℝ)/2 = -4 by norm_num] at hm
  have ht : d^8 ≤ U.src.K₂ * (P.κ' * (P.L:ℝ)^(-2:ℝ))^(-4:ℝ) * envelope A X ζ :=
    hm.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h₀ ha
      (by norm_num)) U.src.kp.le) he' (zero_le_one.trans he)
      (mul_nonneg U.src.kp.le (Real.rpow_nonneg h₀.le _)))
  rw [polyRadius,mul_pow,momentPrice,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (max (floorRadius D N M) d)^8 ≤ _
  have hf' := le_mul_of_one_le_right (show 0 ≤ floorRadius D N M^8 by positivity) (he.trans he')
  rcases le_total (floorRadius D N M) d with h|h
  · rw [max_eq_right h]
    exact ht.trans (le_add_of_nonneg_left ((by positivity : 0 ≤ floorRadius D N M^8).trans hf'))
  rw [max_eq_left h]
  exact hf'.trans (le_add_of_nonneg_right ((by positivity : 0 ≤ d^8).trans ht))

include G hX hp ht in
theorem Context.density_moment :
    let r := Source.factor A.J.M.P (smearSource j) 1
    Integrable (fun ζ => |r ζ| * envelope A X ζ) A.J.M.P ∧
      (∫ ζ, |r ζ| * envelope A X ζ ∂A.J.M.P) ≤ factorCost N.K₁ T * 2^X.card := by
  obtain ⟨_,_,_,Q⟩ := (G.ready.source.orbit A).2.1
  intro r
  have h := (factor_noise A.J.M hp.1 ht).joint (L := P.L) (e := ε) Q hX.2 0
  rw [zero_reg,mul_one] at h
  exact h

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
