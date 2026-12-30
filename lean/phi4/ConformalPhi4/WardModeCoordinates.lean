import ConformalPhi4.WardModeLinear

/-! The four scalar coordinates of the central projection. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open FSp
inductive Mode where
  | scalar
  | linear
  | square
  | fourth

namespace Mode

def localValue (j : Mode) (v : ℝ) (f V : Field σ hσ X → ℂ) :=
  let a := secondCoef (residual f V) V
  let b := lastCoef V f
  match j with
  | .scalar => matchZero f V + v*a + 3*(v:ℂ)^2*b
  | .linear => firstCoef f V
  | .square => a + 6*(v:ℂ)*b
  | .fourth => b

def total (j : Mode) (L : ℕ) (v : ℝ) (F V : RemainderData σ hσ) :=
  ∑ X ∈ sm L Δ₀, j.localValue v (F X) (V X)

theorem totals (L : ℕ) (v : ℝ) (F V : RemainderData σ hσ) :
    scalar.total L v F V = constantW L v F V ∧ linear.total L v F V = coeff₁ L F V ∧
    square.total L v F V = squareW L v F V ∧ fourth.total L v F V = coeff₄ L F V := by
  simp only [total,localValue,constantW,squareW,coeff₀,coeff₁,coeff₂,coeff₄,sum_add_distrib,mul_sum]
  tauto

theorem map_comb (j : Mode) (v : ℝ) {a b : ℂ} {f g u V : Field σ hσ X → ℂ}
    (hc : Comb a b u f g) (hf : Regular f) (hg : Regular g) (hv : Regular V)
    (B : TraceBound σ hσ X) :
    j.localValue v u V = a * j.localValue v f V + b * j.localValue v g V := by
  have h₂ := (hc.rest V).second (residual_regular hf hv) (residual_regular hg hv) V
  have h₄ := hc.last hf hg hv B
  cases j <;> simp only [localValue,hc.match_zero,hc.first hf hg,h₂,h₄] <;> ring

theorem total_comb (j : Mode) (v : ℝ) (hl : 0 < L) {a b : ℂ} {F G U V : RemainderData σ hσ}
    (hc : ∀ X, IsPoly L 0 X → Comb a b (U X) (F X) (G X))
    (hf : ∀ X, IsPoly L 0 X → Regular (F X))
    (hg : ∀ X, IsPoly L 0 X → Regular (G X))
    (hv : ∀ X, IsPoly L 0 X → Regular (V X))
    (hB : ∀ X, IsPoly L 0 X → TraceBound σ hσ X) :
    j.total L v U V = a * j.total L v F V + b * j.total L v G V := by
  rw [total,total,total,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun X hx => ?_
  have hX : IsPoly L 0 X := ((mem_sm_iff hl).mp hx).1
  exact j.map_comb v (hc X hX) (hf X hX) (hg X hX) (hv X hX) (hB X hX)

end Mode
end
end ConformalPhi4.BMS.Projection
