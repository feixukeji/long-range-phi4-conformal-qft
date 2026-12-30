import ConformalQFT.MeshKernels
import ConformalQFT.MeshDyadic
import ConformalQFT.MeshPowerSumLayers

/-! Integrals of the new mesh correction at a single step. The truncation
radius is `1/L` even when the new mesh is much finer. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ConformalPhi4 Set Shell
open scoped SchwartzMap FourierTransform

private lemma compare_added {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ E : Finset Site,
      ∀ q : ℝ, (3-2*s)*j ≤ q →
      let d := spacing L (k+1)
      ∃ D : Finset Site, (∀ z ∈ D, ‖d • embed z‖ ≤ 1) ∧
        d^3 * (∑ z ∈ E, |added F s L k j z|) ≤
          A * (d^3 * ∑ z ∈ D, (max ‖d • embed z‖ L⁻¹)^(-q)) := by
  obtain ⟨A, ha, h⟩ := power_bounds hB hF hn j
  refine ⟨A, ha, fun s hs L hL k E q hq => ?_⟩
  intro d
  let D := E.filter fun z => ‖d • embed z‖ ≤ 1
  have hD (z : Site) (hz : z ∈ D) : ‖d • embed z‖ ≤ 1 := (Finset.mem_filter.mp hz).2
  have he : (∑ z ∈ D, |added F s L k j z|) = ∑ z ∈ E, |added F s L k j z| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hz' => ?_
    have hr : 1 < ‖d • embed z‖ := lt_of_not_ge fun hu => hz' (Finset.mem_filter.mpr ⟨hz, hu⟩)
    rw [added_support hB hF hn hs hL k j ((by norm_num : (1:ℝ)/32 < 1).trans hr), abs_zero]
  have hl := zero_lt_one.trans_le hL
  have hd : 0 < d := by unfold d spacing; positivity
  refine ⟨D, hD, ?_⟩
  rw [← he, mul_left_comm A]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd.le 3)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hr : 0 < max ‖d • embed z‖ L⁻¹ := (inv_pos.mpr hl).trans_le (le_max_right ..)
  have hu := max_le (hD z hz) (inv_le_one_of_one_le₀ hL)
  exact (h s hs L hL k z).1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hu (neg_le_neg hq)) ha.le)

/-- Uniform bounds for the second, third and fourth added powers.
The fourth retains its exact exponent `4(3-2s)-3 = 3-2(4s-3)`. -/
theorem added_integrals {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (2:ℝ), ∀ k : ℕ, ∀ E : Finset Site,
      let cost := fun j => (spacing L (k+1))^3 * (∑ z ∈ E, |added F s L k j z|)
      cost 2 ≤ C * Real.log L ∧ cost 3 ≤ C * L^(3/2:ℝ) ∧ cost 4 ≤ C * L^(3-2*(4*s-3)) := by
  obtain ⟨A₂, ha₂, h₂⟩ := compare_added hB hF hn 2
  obtain ⟨A₃, ha₃, h₃⟩ := compare_added hB hF hn 3
  obtain ⟨A₄, ha₄, h₄⟩ := compare_added hB hF hn 4
  let C := max (A₂ * (432 / Real.log 2)) (max (A₃*432) (A₄*432))
  have hc₂ : A₂ * (432 / Real.log 2) ≤ C := le_max_left ..
  have hc₃ : A₃*432 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hc₄ : A₄*432 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, lt_of_lt_of_le (by positivity) hc₃, fun s hs L hL k E => ?_⟩
  have h1 := one_le_two.trans hL
  have hl := zero_lt_one.trans_le h1
  have hd : 0 < spacing L (k+1) := by unfold spacing; positivity
  have hdL : spacing L (k+1) ≤ L⁻¹ := by
    refine inv_anti₀ hl ?_
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ k+1 by omega)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D, hD, hb⟩ := h₂ s hs L h1 k E 3 (by push_cast; linarith [hs.1])
    refine hb.trans ((mul_le_mul_of_nonneg_left (PowerSum.critical hL hd hdL D hD) ha₂.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₂ (Real.log_nonneg h1)
  · obtain ⟨D, hD, hb⟩ := h₃ s hs L h1 k E (9/2) (by push_cast; linarith [hs.1])
    have hu := PowerSum.supercritical h1 hd hdL (by norm_num : (4:ℝ) ≤ 9/2) D hD
    refine hb.trans ((mul_le_mul_of_nonneg_left hu ha₃.le).trans ?_)
    rw [← mul_assoc, show (9/2:ℝ)-3 = 3/2 by norm_num]
    exact mul_le_mul_of_nonneg_right hc₃ (by positivity)
  · obtain ⟨D, hD, hb⟩ := h₄ s hs L h1 k E ((3-2*s)*4) (by norm_num)
    have hq : 4 ≤ (3-2*s)*4 := by linarith [hs.2]
    have hu := PowerSum.supercritical h1 hd hdL hq D hD
    refine hb.trans ((mul_le_mul_of_nonneg_left hu ha₄.le).trans ?_)
    rw [← mul_assoc, show (3-2*s)*4-3 = 3-2*(4*s-3) by ring]
    exact mul_le_mul_of_nonneg_right hc₄ (by positivity)

end ConformalQFT.Lattice.Mesh
