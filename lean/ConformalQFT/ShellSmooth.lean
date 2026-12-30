import ConformalQFT.ShellExtension
import ConformalQFT.ShellInversion
import ConformalQFT.ShellSpatial
import Mathlib.Algebra.Order.Field.Pointwise

/-! Identification of the continuous extensions on mesh points.
For positive mesh depth they have the same starting length after the
change of units. The length interval can be finite or unbounded. -/
open MeasureTheory Set Filter Topology
open scoped Real SchwartzMap Pointwise FourierTransform ContDiff
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1300000

variable {F : 𝓢(ℝ,ℝ)} {u : 𝓢(R3,ℝ)} {s L H : ℝ} {A : Set ℝ}

lemma target_formula (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hA : A ⊆ Ioi 1) (x : R3) :
    limitKernel F s A x = ∫ r in A, r^(2*s-4) * u (r⁻¹ • x) := by
  rw [limitKernel,synthesis_eq (target_integrable F hs hA)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hA (le_refl (volume : Measure ℝ)))
    (ae_restrict_mem measurableSet_Ioi)] with r hr
  exact angular_profile hu (zero_lt_one.trans hr) x

lemma extension_grid (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hH : 1 ≤ H)
    (hA : A ⊆ Ioi 1) (z : Site) :
    extension F s H A (H⁻¹ • embed z) =
      H^(3-2*s) * (∫ ℓ in H • A, kernel F s ℓ z / ℓ) := by
  have hp := zero_lt_one.trans_le hH
  rw [extension,synthesis_eq (grid_integrable F hs hH hA)]
  let f (ℓ : ℝ) := kernel F s ℓ z / ℓ
  have he : (∫ ℓ in H • A, f ℓ) = ∫ r in A, H * f (H*r) := by
    rw [integral_const_mul]
    have h := Measure.setIntegral_comp_smul_of_pos volume f A hp
    rw [Module.finrank_self,pow_one,smul_eq_mul] at h
    exact ((congrArg (H * ·) h).trans (mul_inv_cancel_left₀ hp.ne' _)).symm
  rw [he,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hA (le_refl (volume : Measure ℝ)))
    (ae_restrict_mem measurableSet_Ioi)] with r hr
  refine (angular_scaledBand F s (zero_lt_one.trans hr) hp z).trans ?_
  unfold f
  rw [← mul_div_assoc H, mul_div_mul_left _ _ hp.ne']

theorem mesh_values (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hL : 1 ≤ L)
    {k : ℕ} (hk : k ≠ 0) (z : Site) :
    let Δ := (3-2*s)/2
    let x := (L^k)⁻¹ • embed z
    extension F s (L^k) (Ioi 1) x = covariance F s Δ L k z ∧
    extension F s (L^k) (Ioc 1 L) x = fluctuation F s Δ L k z := by
  intro Δ x
  have hH : 1 ≤ L^k := one_le_pow₀ hL
  have hH' := zero_lt_one.trans_le hH
  have hd : 2*Δ = 3-2*s := by unfold Δ; ring
  unfold x
  rw [extension_grid F hs hH (Subset.refl (Ioi 1)),extension_grid F hs hH Ioc_subset_Ioi_self,
    LinearOrderedField.smul_Ioi hH',LinearOrderedField.smul_Ioc hH',mul_one,
    covariance,fluctuation,block,block,hd,lower,if_neg hk,pow_succ]
  exact ⟨rfl,rfl⟩

theorem smooth_shells (F : 𝓢(ℝ,ℝ)) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ x : R3,
      ‖iteratedFDeriv ℝ j (extension F s (L^k) (Ioi 1) - limitKernel F s (Ioi 1)) x‖ +
      ‖iteratedFDeriv ℝ j (extension F s (L^k) (Ioc 1 L) - limitKernel F s (Ioc 1 L)) x‖ ≤
        C * (L^k)⁻¹^2 := by
  obtain ⟨C,hC,h⟩ := smooth_comparison F j
  refine ⟨C+C,add_pos hC hC,fun s hs L hL k x => ?_⟩
  have h' := h s hs (L^k) (one_le_pow₀ hL)
  rw [add_mul]
  exact add_le_add (h' _ (Subset.refl _) x) (h' _ Ioc_subset_Ioi_self x)

end
end ConformalQFT.Lattice.Shell
