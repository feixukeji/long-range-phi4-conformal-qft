import ConformalPhi4.WardOddResponse
import ConformalPhi4.WardCut3

/-! The local even polynomial in the bare defect. -/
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

def defectFour (ε g : ℝ) := (4 * scalingDimension ε - 3)*g
def defectTwo (ε m : ℝ) := (2 * scalingDimension ε - 3)*m

def evenData (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) (z : E3) :=
  defectFour ε g • wickData A g m 0 y z .fourth + defectTwo ε m • wickData A g m 0 y z .square

def evenPrice₀ (P : Plan N) (ε g m : ℝ) :=
  |defectFour ε g| * wickPrice P ε .fourth + |defectTwo ε m| * wickPrice P ε .square

lemma evenPrice₀_nn (A : D.Dynamics P ε) (g m : ℝ) : 0 ≤ evenPrice₀ P ε g m :=
  add_nonneg (mul_nonneg (abs_nonneg _) (wickPrice_pos A _).le)
    (mul_nonneg (abs_nonneg _) (wickPrice_pos A _).le)

include F hy in
theorem even_input {z : E3} (hz : z ∈ cube y.pos) :
    ∃ v : RealAt A y, v.val.val = evenData A g m y z ∧
      Parity A (PairPlan.sign false) v.val.val ∧ Spare v.val (evenPrice₀ P ε g m) := by
  obtain ⟨w₄,h₄,hp₄,hs₄⟩ := F.wick_spare hy hz .fourth 0
  obtain ⟨w₂,h₂,hp₂,hs₂⟩ := F.wick_spare hy hz .square 0
  let v := defectFour ε g • w₄ + defectTwo ε m • w₂
  refine ⟨v,?_,?_,(hs₄.smul _).add (hs₂.smul _)⟩
  · simp only [v,evenData,Submodule.coe_add,Submodule.coe_smul_of_tower,h₄,h₂]
  · intro X φ
    simp only [v,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
      hp₄ X φ,hp₂ X φ,PairPlan.sign,isOdd,Bool.false_eq_true,if_false,one_mul]

lemma even_eval (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) {z : E3} (hz : z ∈ cube y.pos) (φ : Sm) :
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ
    evenData A g m y z {y} ψ * Complex.exp (potentialAt A g m 0 {y} ψ) =
      (Ward1.NN (scalingDimension ε) g m (variance₀ A) ((φ:E3 → ℝ) z) : ℂ) := by
  intro ψ
  have he : evaluate (anchor y) z ψ = (φ:E3 → ℝ) z := by
    rw [evaluate,trace_restrictSmooth _ _ _ hz,show (zeroIndex 2).val = 0 from rfl,pa_zero]
  have hh (j : Wick.Power) : wickData A g m 0 y z j {y} ψ *
      Complex.exp (potentialAt A g m 0 {y} ψ) =
      (j.poly (variance₀ A) ((φ:E3 → ℝ) z) : ℂ) := by
    rw [wickData,at_anchor,mark,potentialAt,mul_assoc,← Complex.exp_add,neg_add_cancel,
      Complex.exp_zero,mul_one,Wick.poly,he]; rfl
  simp only [evenData,Pi.add_apply,Pi.smul_apply,Complex.real_smul,add_mul,mul_assoc,hh]
  simp only [Power.poly,wick4,wick2,defectFour,defectTwo,Ward1.NN]
  push_cast; ring

def evenPoint (A : D.Dynamics P ε) (g m : ℝ) (r : ℕ) (f : Test) (n l : ℕ) (x : R3) :=
  insertionValue A g m n l r f (evenData A g m (bareAnchor P.L n x) ((P.L:ℝ)^n • x.ofLp))

include G in
theorem Context.even_runs (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    Abstract.Runs P.L (scalingDimension ε) false (fun i => rawRate C ^ i)
      (evenPoint A g m r f) :=
  G.raw_runs hf hr (evenPrice₀_nn A g m) (fun n x => F.even_input rfl (bare_cube P.L n x))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
