import ConformalQFT.BridgePositiveOrder
import ConformalQFT.MeshReference
import ConformalQFT.ShellInversion

/-! Inverting the reference spectrum above length `L`. The angular
frequency convention is shared by the two spectra; the spatial prefactor
comes from the length substitution after Fourier inversion. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC
open scoped Real FourierTransform SchwartzMap InnerProductSpace
open private angular_inverse integral_dilate from ConformalQFT.ShellInversion
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600
set_option Elab.async false

variable {F : 𝓢(ℝ,ℝ)} {v : 𝓢(R3,ℝ)} {s L a : ℝ}

lemma measurable_square (F : 𝓢(ℝ,ℝ)) (a : ℝ) :
    Measurable (Function.uncurry (radialBand (square F a))) := by
  unfold Function.uncurry radialBand square
  fun_prop

lemma joint_square (hs : s ≤ 1) (hL : 1 ≤ L)
    (hv : ∀ p : R3, 𝓕 (toC v) ((2*π)⁻¹ • p) = (square F a ‖p‖ : ℂ)) :
    Integrable (Function.uncurry (dilation s (radialBand (square F a))))
      ((volume.restrict (Ioi L)).prod volume) := by
  let W (p : R3) := |square F a ‖p‖| * ‖p‖^0
  have hi : Integrable W := by
    refine (((𝓕 (toC v)).integrable (μ := volume)).comp_smul
      (by positivity : (2*π)⁻¹ ≠ (0:ℝ))).norm.congr (ae_of_all _ fun p => ?_)
    change ‖𝓕 (toC v) ((2*π)⁻¹ • p)‖ = W p
    rw [hv,Complex.norm_real,Real.norm_eq_abs]
    simp only [W,pow_zero,mul_one]
  have hc : 0 ≤ ∫ p, W p := integral_nonneg fun p => by unfold W; positivity
  have h := (mixture_moment (n := 0) hs hc (Ioi_subset_Ioi hL)
    (measurable_square F a) (fun _ _ => ⟨hi,le_rfl⟩)).1
  simpa only [pow_zero,mul_one] using! h

private lemma one_length {r : ℝ} (hr : 0 < r) (s : ℝ)
    (hv : ∀ p : R3, 𝓕 (toC v) ((2*π)⁻¹ • p) = (square F a ‖p‖ : ℂ)) (x : R3) :
    angular (dilation s (radialBand (square F a)) r) x = r^(2*s-4) * v (r⁻¹ • x) := by
  let W (p : R3) := square F a ‖p‖ * Real.cos ⟪p,r⁻¹ • x⟫_ℝ
  have he (p : R3) : dilation s (radialBand (square F a)) r p * Real.cos ⟪p,x⟫_ℝ =
      r^(2*s-1) * W (r • p) := by
    unfold W dilation radialBand
    rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hr.ne',mul_assoc]
  have hu : (∫ p, W p) / (2*π)^3 = v (r⁻¹ • x) :=
    angular_inverse (w := fun p => square F a ‖p‖) hv _
  rw [angular,← hu]
  simp_rw [he]
  rw [integral_const_mul,integral_dilate W hr,
    show 2*s-4 = (2*s-1) - (↑(3:ℕ):ℝ) by push_cast; ring,Real.rpow_sub_natCast hr.ne']
  ring

lemma invert_square (hs : s ≤ 1) (hL : 1 ≤ L)
    (hv : ∀ p : R3, 𝓕 (toC v) ((2*π)⁻¹ • p) = (square F a ‖p‖ : ℂ)) (x : R3) :
    angular (mixture s (radialBand (square F a)) (Ioi L)) x =
      L^(-(3-2*s)) * Cov141.PU (3-2*s) v 0 1 (L⁻¹ • x) := by
  have hp := zero_lt_one.trans_le hL
  have h := integral_comp_mul_left_Ioi'
    (fun r : ℝ => r^(2*s-4) * v (r⁻¹ • x)) 1 hp
  rw [mul_one,smul_eq_mul] at h
  refine (synthesis_eq (joint_square hs hL hv) x).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => one_length (hp.trans hr) s hv x)).trans ?_
  rw [← h,← length_inversion,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' := zero_lt_one.trans (show 1 < r from hr)
  have he : L * L^(2*s-4) = L^(-(3-2*s)) := by
    rw [show -(3-2*s) = 1 + (2*s-4) by ring,Real.rpow_add hp,Real.rpow_one]
  rw [Real.mul_rpow hp.le hr'.le,mul_inv_rev,mul_smul,← mul_assoc,← mul_assoc,he,mul_assoc]

end
end ConformalQFT.Lattice.Shell.Bridge
