import ConformalPhi4.WardWickNorm
import ConformalPhi4.WardCut

/-! A uniform jet budget at an arbitrary point for the derivative
of the Wick-ordered bare potential. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1200000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (B : TraceBound σ hσ X)
local notation "VX" => Field σ hσ X

def slope (x : X) (z : E3) (g m v : ℝ) (φ : VX) : ℂ :=
  Ward1.v1 g m v (evaluate x z φ)

def slopeCost (g m v h : ℝ) :=
  ENNReal.ofReal ‖((4*g:ℝ):ℂ)‖ * (ENNReal.ofReal h)^3 +
    ENNReal.ofReal ‖((2*m-12*g*v:ℝ):ℂ)‖ * ENNReal.ofReal h

lemma slopeCost_fin (g m v h : ℝ) : slopeCost g m v h ≠ ⊤ := by
  unfold slopeCost; finiteness

include hz B in
theorem slope_jet (g m v : ℝ) {h : ℝ} (hh : 0 < h) (φ : VX) :
    JetBound h φ (slope x z g m v) (size h φ ^ 3 * slopeCost g m v h) := by
  let a : ℂ := ((4*g:ℝ):ℂ)
  let b : ℂ := ((2*m-12*g*v:ℝ):ℂ)
  let t := read (hσ := hσ) x hz (zeroIndex 2)
  have he : slope (hσ := hσ) x z g m v = fun ψ => a * (t ψ * t ψ * t ψ) + b * t ψ := by
    funext ψ
    change (Ward1.v1 g m v (evaluate x z ψ) : ℂ) =
      a * ((evaluate x z ψ:ℂ) * evaluate x z ψ * evaluate x z ψ) + b * evaluate x z ψ
    unfold a b Ward1.v1
    push_cast; ring
  rw [he]
  have ht := read_bound x hz B hh φ (zeroIndex 2)
  have ht' := ((ht.mul ht hh.le).mul ht hh.le)
  have hconst (a : ℂ) : JetBound h φ (fun _ => a) (ENNReal.ofReal ‖a‖) :=
    ⟨Regular.const _,fieldJet_const_le φ h _⟩
  have h₁ := (hconst a).mul ht' hh.le
  have h₂ := (hconst b).mul ht hh.le
  have hu : 1 ≤ size h φ :=
    ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left (div_nonneg (apply_nonneg _ _) hh.le))
  have hv : size h φ ≤ size h φ ^ 3 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ hu (by decide))
  refine ⟨(h₁.add h₂).1,(h₁.add h₂).2.trans ?_⟩
  unfold slopeCost
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold a; ring
  · rw [mul_left_comm (size h φ ^ 3)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv zero_le) zero_le

include hz in
lemma slope_flip (g m v : ℝ) (φ : VX) :
    slope x z g m v (-φ) = -slope x z g m v φ := by
  have he : evaluate x z (-φ) = -evaluate x z φ := map_neg (atPoint x (zeroIndex 2) z hz) φ
  rw [slope,slope,he,Ward1.v1,Ward1.v1]; push_cast; ring

lemma slope_smooth (g m v : ℝ) (φ : Sm) (hz : z ∈ cube x.val.pos) :
    slope x z g m v (restrictSmooth σ hσ X φ) = (Ward1.v1 g m v ((φ:E3 → ℝ) z) : ℂ) := by
  rw [slope,evaluate,trace_restrictSmooth _ _ _ hz,show (zeroIndex 2).val = 0 from rfl,pa_zero]

end
end ConformalPhi4.BMS.Wick
