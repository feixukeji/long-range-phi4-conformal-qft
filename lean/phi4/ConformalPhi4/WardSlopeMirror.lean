import ConformalPhi4.WardSlopeAverage
import ConformalPhi4.WardWickSymmetry
import ConformalPhi4.TheoremDShell

/-! Symmetries of the integrated slope, and its value on a smooth
field. Reflection uses the almost-everywhere trace relation. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1400000
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x : X)
  (B : TraceBound σ hσ X) {h : ℝ} {z : E3} {g m c : ℝ}
local notation "VX" => Field σ hσ X
open scoped ComplexConjugate
open FC.DCutoff (euclid)
variable {Y : Finset Blk} (D : DCutoff) {w : E3 → ℝ}

lemma avgSlope_real (g m c : ℝ) (φ : VX) :
    conj (avgSlope x w g m c φ) = avgSlope x w g m c φ := by
  rw [avgSlope,← integral_conj]
  simp only [Wick.slope,map_mul,Complex.conj_ofReal]

lemma avgSlope_flip (g m c : ℝ) (φ : VX) :
    avgSlope x w g m c (-φ) = -avgSlope x w g m c φ := by
  rw [avgSlope,avgSlope,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas x.val)] with z hz
  rw [slope_flip _ (cb_sub_cube hz),mul_neg]

lemma avgSlope_reflect {i : Fin 3} (y : Y) (he : y.val = reflectBlock i x.val)
    {φ : VX} {ψ : Field σ hσ Y} (h : Mirror.Rel i φ ψ) (g m c : ℝ) :
    avgSlope y D.shell g m c ψ = avgSlope x D.shell g m c φ := by
  have ht (z : E3) : (D.shell : E3 → ℝ) (reflectE i z) = (D.shell : E3 → ℝ) z := by
    rw [D.shell_eq,D.shell_eq]
    exact D.u_invariant (reflectCoordIso i) (euclid z)
  rw [avgSlope,avgSlope,Mirror.integral_cb i x.val y.val he]
  refine integral_congr_ae ?_
  filter_upwards [h.trace x y he (zeroIndex 2)] with z hz
  have hv : evaluate y z ψ = evaluate x (reflectE i z) φ := by
    simpa [evaluate,zeroIndex] using hz
  rw [Wick.slope,Wick.slope,ht,hv]

lemma avgSlope_smooth (w : E3 → ℝ) (g m c : ℝ) (φ : Sm) :
    avgSlope x w g m c (restrictSmooth σ hσ X φ) =
      ((∫ z in cb x.val, w z * Ward1.v1 g m c ((φ : E3 → ℝ) z)) : ℝ) := by
  rw [avgSlope,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas x.val)] with z hz
  rw [slope_smooth _ _ _ _ _ (cb_sub_cube hz),Complex.ofReal_mul]

end
end ConformalPhi4.BMS.Wick
