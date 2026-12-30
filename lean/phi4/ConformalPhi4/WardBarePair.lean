import ConformalPhi4.WardOddResponse

/-! The even product of two first derivatives, on one block or
on a pair of touching blocks. -/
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
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)
open Wick
variable {X : Finset Blk}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open private connected_pair from ConformalPhi4.BMSExtractionGeometry

def slopeProduct (A : D.Dynamics P ε) (g m : ℝ) (x y : X) (z t : E3) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :=
  slope x z g m (variance₀ A) φ * slope y t g m (variance₀ A) φ

def twoPrice (A : D.Dynamics P ε) (g m : ℝ) :=
  let b := slopeCost g m (variance₀ A) A.S.rg.h
  max (polyPrice A 1 6 (b*b)) (polyPrice A 2 6 (b*b))

lemma twoPrice_nn (A : D.Dynamics P ε) (g m : ℝ) : 0 ≤ twoPrice A g m :=
  ENNReal.toReal_nonneg.trans (le_max_left _ _)

def leftSite (y y' : Blk) : ({y,y'} : Finset Blk) := ⟨y,by simp⟩
def rightSite (y y' : Blk) : ({y,y'} : Finset Blk) := ⟨y',by simp⟩

def twoData (A : D.Dynamics P ε) (g m : ℝ) (y y' : Blk) (z t : E3) :=
  pin A {y,y'} (densityMark A g m {y,y'} (slopeProduct A g m (leftSite y y') (rightSite y y') z t))

include F hy in
theorem two_input {y' : Blk} (hy' : y'.lev = 0) (ht : Tch P.L y y') {z t : E3}
    (hz : z ∈ cube y.pos) (ht' : t ∈ cube y'.pos) :
    ∃ v : RealAt A y, v.val.val = twoData A g m y y' z t ∧
      Parity A (PairPlan.sign false) v.val.val ∧ Spare v.val (twoPrice A g m) := by
  let D₀ : Finset Blk := {y,y'}
  have hX : IsPoly P.L 0 D₀ := ⟨connected_pair ht,by simp [D₀,hy,hy']⟩
  have hc : D₀.card = 1 ∨ D₀.card = 2 := by
    by_cases h : y = y' <;> simp [D₀,h]
  have h₁ := slope_jet (leftSite y y') hz (A.trace_bound hX.2) g m (variance₀ A) A.radius_pos
  have h₂ := slope_jet (rightSite y y') ht' (A.trace_bound hX.2) g m (variance₀ A) A.radius_pos
  let f := slopeProduct A g m (leftSite y y') (rightSite y y') z t
  let b := slopeCost g m (variance₀ A) A.S.rg.h
  have hr : Regular f := (h₁ 0).1.mul (h₂ 0).1
  have hp : ∀ φ, f (-φ) = PairPlan.sign false * f φ := by
    intro φ; unfold f slopeProduct
    rw [slope_flip _ hz,slope_flip _ ht',neg_mul_neg]
    simp [PairPlan.sign]
  have hf : ∀ φ, conj (f φ) = f φ := by
    intro φ; simp only [f,slopeProduct,Wick.slope,map_mul,Complex.conj_ofReal]
  have hb : Budget A.S.rg.h 6 f (b*b) := by
    intro φ
    exact ((h₁ φ).mul (h₂ φ) A.radius_pos.le).2.trans_eq (by unfold b; ring)
  obtain ⟨v,hv,hpv,hv'⟩ := F.polynomial_input hX (show y ∈ D₀ by simp [D₀]) (by omega)
    f hr hf hp (by decide : 6 ≤ 9)
    (ENNReal.mul_ne_top (slopeCost_fin _ _ _ _) (slopeCost_fin _ _ _ _)) hb
  refine ⟨v,hv,hpv,hv'.mono ?_⟩
  change polyPrice A D₀.card 6 (b*b) ≤ _
  rcases hc with h|h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

lemma two_eval (A : D.Dynamics P ε) (g m : ℝ) (y y' : Blk) {z t : E3}
    (hz : z ∈ cube y.pos) (ht : t ∈ cube y'.pos) (φ : Sm) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ {y,y'} φ
    twoData A g m y y' z t {y,y'} ψ * Complex.exp (potentialAt A g m 0 {y,y'} ψ) =
      ((Ward1.v1 g m (variance₀ A) ((φ:E3 → ℝ) z) *
        Ward1.v1 g m (variance₀ A) ((φ:E3 → ℝ) t) : ℝ) : ℂ) := by
  intro ψ
  rw [twoData,pin_self,densityMark,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,
    mul_one,slopeProduct,Complex.ofReal_mul]
  exact congrArg₂ (· * ·) (slope_smooth _ _ _ _ _ hz) (slope_smooth _ _ _ _ _ ht)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
