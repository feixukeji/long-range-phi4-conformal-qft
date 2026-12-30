import ConformalQFT.BridgePositiveShape

/-! Normalization in angular frequency. The reference square on a ray
has total mass one with precisely the exponent of the lattice profile. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC
open scoped Real SchwartzMap FourierTransform
open private reference_square reference_ray from ConformalQFT.ShellReference
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def ray (s : ℝ) (w : ℝ → ℝ) (x : ℝ) := x^(2*s-1) * w x
def square (F : ℝ → ℝ) (a x : ℝ) := (a * F x)^2

theorem reference {F : 𝓢(ℝ,ℝ)} {D : DCutoff} {G : 𝓢(R3,ℝ)}
    (hg : ∀ x, D.g x = G x)
    (hG : ∀ p : R3, 𝓕 (toC G) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hn : UV.Normalized (UV.bump D a ha) ((3-2*s)/2)) :
    (∫ x in Ioi (0:ℝ), ray s (square F a) x) = 1 ∧
    ∃ v : 𝓢(R3,ℝ), (∀ x, v x = (UV.bump D a ha).u x) ∧
      ∀ p : R3, 𝓕 (toC v) ((2*π)⁻¹ • p) = (square F a ‖p‖ : ℂ) := by
  obtain ⟨U,hu,hw⟩ := hn
  rw [show 3-2*((3-2*s)/2) = 2*s by ring] at hw
  have hr (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : U (A x) = U x := by
    rw [← hu,← hu,DCutoff.radial]
  have he : U = a • G := by
    ext1 x
    rw [← hu]
    change a * D.g x = a * G x
    rw [hg]
  have hft (p : R3) : ‖𝓕 (toC U) ((2*π)⁻¹ • p)‖^2 = square F a ‖p‖ := by
    have e : toC U = a • toC G := by
      rw [he]
      exact map_smul (SchwartzMap.postcompCLM Complex.ofRealCLM) a G
    rw [e,FourierTransform.fourier_smul,smul_apply,norm_smul,hG,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,← abs_mul,sq_abs]
    rfl
  constructor
  · let p := (2*π)⁻¹ • UV.axis
    have hp : ‖p‖ = (2*π)⁻¹ := by
      rw [norm_smul_of_nonneg (by positivity)]
      simp [UV.axis]
    have hn' : p ≠ 0 := norm_pos_iff.mp (hp.trans_gt (by positivity))
    have h := reference_ray (by positivity : 0 < 2*s) hr hw hn'
    rw [hp,mul_inv_cancel₀ (by positivity),Real.one_rpow] at h
    refine Eq.trans ?_ h
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr' => ?_
    have h' := hft (r • UV.axis)
    rw [smul_comm,norm_smul_of_nonneg (le_of_lt hr'),show ‖UV.axis‖ = 1 by simp [UV.axis],
      mul_one] at h'
    exact congrArg (r^(2*s-1) * ·) h'.symm
  obtain ⟨v,hv,ht⟩ := reference_square hu hr
  exact ⟨v,hv,fun p => (ht _).trans (congrArg Complex.ofReal (hft p))⟩

end
end ConformalQFT.Lattice.Shell.Bridge
