import ConformalPhi4.WardProbeDensity

/-! An explicit polynomial majorant of degree four for the
interaction, valid on a region of arbitrary cardinality. -/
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

lemma scalar_bound {c t s : ℝ} (hs : 1 ≤ s) (hc : |c| ≤ s) (ht : |t| ≤ s) :
    |probeScalar p c t| ≤ 10*s^4 := by
  have hn := zero_le_one.trans hs
  have h₀ : 1 ≤ s^4 := one_le_pow₀ hs
  have h₁ := le_self_pow₀ hs (by decide : (4:ℕ) ≠ 0)
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h₃ := pow_le_pow_right₀ hs (by decide : 2 ≤ (4:ℕ))
  cases p with
  | none => rw [probeScalar,abs_one]; linarith
  | some j =>
    cases j with
    | linear => exact ht.trans (by linarith)
    | square =>
      refine (abs_sub _ _).trans ?_
      rw [abs_pow]; linarith
    | fourth =>
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      rw [abs_pow,abs_mul,abs_mul,abs_pow,abs_mul,abs_pow]
      rw [abs_of_pos (by norm_num : (0:ℝ)<6),abs_of_pos (by norm_num : (0:ℝ)<3)]
      have hv := mul_le_mul hc h₂ (by positivity) hn
      have h₄ := pow_le_pow_right₀ hs (by decide : 3 ≤ (4:ℕ))
      linarith [pow_le_pow_left₀ (abs_nonneg _) ht 4,pow_le_pow_left₀ (abs_nonneg _) hc 2]

def couplingPrice (P : Plan N) := (2+P.A)*P.A

lemma couplingPrice_pos (P : Plan N) : 0 < couplingPrice P := by
  have := P.Ap
  unfold couplingPrice; positivity

include F in
lemma coupling_price (n : ℕ) :
    ‖(A.input g m n).g‖ + ‖(A.input g m n).m‖ ≤ couplingPrice P * ε := by
  let u := A.input g m n
  let b := D.center P.L ε
  have hc := F.critical.couplings F.small.1.1 n
  have hg : 0 < b := A.S.pos
  have hg' : b ≤ 1 := A.S.range.2.trans F.small.1.1
  have ha := P.Ap
  have h₁ : ‖u.g‖ ≤ 2*b := by
    have h := norm_le_norm_sub_add u.g (b:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg hg.le] at h
    linarith only [h,show ‖u.g-(b:ℂ)‖ ≤ b/2 from hc.1,hg]
  have h₂ : ‖u.m‖ ≤ P.A*b := hc.2.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_ge hg hg' (by norm_num : (1:ℝ) ≤ 2-1/6)).trans_eq
      (Real.rpow_one _)) ha.le)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul,couplingPrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left A.S.range.2 (by positivity)

include F in
theorem small_potential (n : ℕ) (φ : VX) {s : ℝ} (hs : 1 ≤ s) (hk : N.K₁ ≤ s)
    (hφ : directionNorm A.S.rg.σ A.S.rg.hσ X φ ≤ s) :
    ‖potentialAt A g m n X φ‖ ≤ X.card * (couplingPrice P * ε * (10*s^4)) := by
  let c := (A.J.D.C : E3 → ℝ) 0
  let u := A.input g m n
  have hc : |c| ≤ s := (c_bound A).trans hk
  unfold potentialAt potential
  refine (norm_sum_le _ _).trans ?_
  have e : (X.card : ℝ) * (couplingPrice P * ε * (10*s^4)) =
      ∑ _ : X, couplingPrice P * ε * (10*s^4) := by simp
  rw [e]
  refine sum_le_sum fun i _ => ?_
  rw [Set.univ_inter]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cb i.val)
    (C := couplingPrice P * ε * (10*s^4)) (by simp [cb_vol]) (fun y hy => ?_)).trans_eq
      (by simp [Measure.real,cb_vol])
  have ht := (trace_le_direction φ i (zeroIndex 2) (cb_sub_cube hy)).trans hφ
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left (scalar_bound (some .fourth) hs hc ht)
    (norm_nonneg u.g)) (mul_le_mul_of_nonneg_left (scalar_bound (some .square) hs hc ht)
      (norm_nonneg u.m))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (coupling_price (F := F) n) (by positivity)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
