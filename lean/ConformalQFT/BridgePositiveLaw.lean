import ConformalQFT.BridgePositiveInversion
import ConformalQFT.ShellLaw

/-! The positive spectral difference inherits every absolute moment
from the lattice profile. Changing its value at the zero frequency
does not affect the covariance, even on the spatial diagonal. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC
open scoped Real FourierTransform SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option Elab.async false

private lemma difference {u v : R3 → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable u) (hj : Integrable v)
    (hm : ∀ j : ℕ, Integrable (fun p => |u p| * ‖p‖^j))
    (hv' : ∀ p, 0 ≤ v p) (h : ∀ p, p ≠ 0 → v p ≤ u p) :
    ∃ P : Measure Sm, Gaussian (fun x => angular u x - angular v x) P := by
  let w (p : R3) := max (u p - v p) 0
  have hw : Measurable w := (hu.sub hv).max measurable_const
  have hp (p) : 0 ≤ w p := le_max_right ..
  have he : w =ᵐ[volume] u - v := by
    filter_upwards [volume.ae_ne (0:R3)] with p hp'
    exact max_eq_left (sub_nonneg.mpr (h p hp'))
  have hmoment (j : ℕ) : Integrable (fun p => |w p| * ‖p‖^j) := by
    refine (hm j).mono' (hw.abs.mul (measurable_id.norm.pow_const j)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |w p| * ‖p‖^j),abs_of_nonneg (hp p)]
    exact mul_le_mul_of_nonneg_right (max_le ((sub_le_self _ (hv' p)).trans (le_abs_self _))
      (abs_nonneg _)) (by positivity)
  have eq : angular w = fun x => angular u x - angular v x := by
    change angular w = angular u - angular v
    rw [← angular_sub hi hj]
    funext x
    exact congrArg (· / (2*π)^3) (integral_congr_ae
      (he.mono fun p hh => congrArg (· * Real.cos ⟪p,x⟫_ℝ) hh))
  rw [← eq]
  exact angular_law hw hp hmoment

theorem law {F : 𝓢(ℝ,ℝ)} {s L a : ℝ} {v : 𝓢(R3,ℝ)}
    (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hL : 1 ≤ L)
    (hv : ∀ p : R3, 𝓕 (toC v) ((2*π)⁻¹ • p) = (square F a ‖p‖ : ℂ))
    (h : ∀ r > (0:ℝ), (∫ x in Ioi (L*r), ray s (square F a) x) ≤
      ∫ x in Ioi r, ray s (profile F s) x) :
    ∃ P : Measure Sm, Gaussian (fun x => Mesh.low F s x -
      L^(-(3-2*s)) * Cov141.PU (3-2*s) v 0 1 (L⁻¹ • x)) P := by
  have hs' : s ≤ 1 := by linarith [hs.2]
  have hp (p : R3) : 0 ≤ mixture s (radialBand (square F a)) (Ioi L) p :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg ((zero_le_one.trans hL).trans (le_of_lt hr)) _) (sq_nonneg _)
  have hdiff := difference (measurable_mixture s (measurable_target F s) (Ioi 1))
    (measurable_mixture s (measurable_square F a) (Ioi L))
    (target_integrable F hs (Subset.refl _)).integral_prod_right
    (joint_square hs' hL hv).integral_prod_right
    (fun j => ((target_estimate F j).choose_spec.2 s hs _ (Subset.refl _)).2.1)
    hp (spectral_order hL h)
  simp_rw [invert_square hs' hL hv] at hdiff
  exact hdiff

end
end ConformalQFT.Lattice.Shell.Bridge
