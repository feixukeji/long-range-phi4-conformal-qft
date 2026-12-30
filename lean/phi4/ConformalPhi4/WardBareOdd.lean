import ConformalPhi4.WardBareAtom

/-! The odd polynomial entering the Ward identity, with its physical
couplings and variance. -/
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

def variance₀ (A : D.Dynamics P ε) := (A.J.D.C : E3 → ℝ) 0

def derivativeData (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) (z : E3) :=
  pin A {y} (densityMark A g m {y} (slope (anchor y) z g m (variance₀ A)))

def derivativePrice (A : D.Dynamics P ε) (g m : ℝ) :=
  polyPrice A 1 3 (slopeCost g m (variance₀ A) A.S.rg.h)

include F hy in
theorem derivative_input {z : E3} (hz : z ∈ cube y.pos) :
    ∃ v : RealAt A y, v.val.val = derivativeData A g m y z ∧
      Parity A (PairPlan.sign true) v.val.val ∧ Spare v.val (derivativePrice A g m) := by
  have hX := single_poly P.L hy
  have B := A.trace_bound hX.2
  have hj := slope_jet (anchor y) hz B g m (variance₀ A) A.radius_pos
  unfold derivativePrice
  rw [← card_singleton y]
  refine F.polynomial_input hX (mem_singleton_self y) (by simp)
    (slope (anchor y) z g m (variance₀ A)) (hj 0).1 (fun _ => Complex.conj_ofReal _)
    (fun φ => ?_) (by decide) (slopeCost_fin _ _ _ _) (fun φ => (hj φ).2)
  rw [slope_flip _ hz,PairPlan.sign,if_pos rfl,neg_one_mul]

lemma derivative_eval (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) {z : E3} (hz : z ∈ cube y.pos)
    (φ : Sm) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ
    derivativeData A g m y z {y} ψ * Complex.exp (potentialAt A g m 0 {y} ψ) =
      (Ward1.v1 g m (variance₀ A) ((φ:E3 → ℝ) z) : ℂ) := by
  intro ψ
  rw [derivativeData,pin_self,densityMark,mul_assoc,← Complex.exp_add,neg_add_cancel,
    Complex.exp_zero,mul_one]
  exact slope_smooth _ _ _ _ _ hz

def derivativePoint (A : D.Dynamics P ε) (g m : ℝ) (r : ℕ) (f : Test) (n l : ℕ) (x : R3) :=
  insertionValue A g m n l r f
    (derivativeData A g m (bareAnchor P.L n x) ((P.L:ℝ)^n • x.ofLp))

include G in
theorem Context.derivative_runs (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    Abstract.Runs P.L (scalingDimension ε) true (fun i => rawRate C ^ i)
      (derivativePoint A g m r f) :=
  G.raw_runs hf hr (a := derivativePrice A g m) ENNReal.toReal_nonneg
    (fun n x => F.derivative_input rfl (bare_cube P.L n x))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
