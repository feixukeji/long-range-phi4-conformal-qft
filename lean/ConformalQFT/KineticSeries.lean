import ConformalQFT.LatticeDefinitions
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

/-! Expand the difference `12^s - x^s` as a positive sum of powers of `1 - x/12`.
The geometric series is taken inside the Stieltjes integral, including at `x = 0`. -/

namespace ConformalQFT.Lattice

open ConformalPhi4 MeasureTheory Set

noncomputable section

private def density (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.rpowIntegrand₀₁ s t 12 * (t / (t + 12)) * (12 / (t + 12))^n

private lemma density_pos {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (n : ℕ) :
    0 < density s n t := by
  rw [density, Real.rpowIntegrand₀₁_eq_pow_div hs ht.le (by norm_num)]
  positivity

private lemma density_series {s t x : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    (hx : x ∈ Icc (0:ℝ) 12) :
    HasSum (fun n : ℕ => density s n t * (1 - x / 12)^(n+1))
      (Real.rpowIntegrand₀₁ s t 12 - Real.rpowIntegrand₀₁ s t x) := by
  have hx₀ : 0 ≤ x := hx.1
  have hu : 0 ≤ 1 - x / 12 := by linarith [hx.2]
  have hr : 12 / (t + 12) * (1 - x / 12) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  have he : 1 - 12 / (t + 12) * (1 - x / 12) = (t + x) / (t + 12) := by
    field_simp
    ring
  have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
    (Real.rpowIntegrand₀₁ s t 12 * (t / (t + 12)) * (1 - x / 12))
  rw [he, show Real.rpowIntegrand₀₁ s t 12 * (t / (t + 12)) * (1 - x / 12) *
      ((t + x) / (t + 12))⁻¹ = Real.rpowIntegrand₀₁ s t 12 - Real.rpowIntegrand₀₁ s t x by
    rw [Real.rpowIntegrand₀₁_eq_pow_div hs ht.le (by norm_num),
        Real.rpowIntegrand₀₁_eq_pow_div hs ht.le hx.1]
    field_simp
    ring] at h
  refine h.congr_fun fun n => ?_
  rw [density, pow_succ, mul_pow]
  ring

private lemma density_sum {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    HasSum (fun n => density s n t) (Real.rpowIntegrand₀₁ s t 12) := by
  simpa using density_series hs ht (show (0:ℝ) ∈ Icc 0 12 by norm_num)

private lemma density_integrable {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    IntegrableOn (density s n) (Ioi 0) := by
  refine Integrable.mono' (Real.integrableOn_rpowIntegrand₀₁_Ioi hs (by norm_num : (0:ℝ) ≤ 12))
    ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  · exact (show Measurable (density s n) by
      unfold density Real.rpowIntegrand₀₁; fun_prop).aestronglyMeasurable
  · have h := density_sum hs ht
    rw [Real.norm_of_nonneg (density_pos hs ht n).le, ← h.tsum_eq]
    exact h.summable.le_tsum n fun k _ => (density_pos hs ht k).le

private lemma density_integral_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    0 < ∫ t in Ioi 0, density s n t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (density_pos hs ht n).le)
    (density_integrable hs n)]
  refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume
    (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)) (measure_mono ?_)
  exact fun t ht => ⟨(density_pos hs ht n).ne', ht⟩

private lemma series_integral {s x : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 12) :
    HasSum (fun n : ℕ => (∫ t in Ioi 0, density s n t) * (1 - x / 12)^(n+1))
      ((∫ t in Ioi 0, Real.rpowIntegrand₀₁ s t 12) - ∫ t in Ioi 0, Real.rpowIntegrand₀₁ s t x) := by
  have hi := Real.integrableOn_rpowIntegrand₀₁_Ioi hs (by norm_num : (0:ℝ) ≤ 12)
  rw [← integral_sub hi (Real.integrableOn_rpowIntegrand₀₁_Ioi hs hx.1)]
  simp_rw [← integral_mul_const]
  refine hasSum_integral_of_dominated_convergence (density s)
    (fun n => ((density_integrable hs n).1.mul_const _)) ?_ ?_ ?_ ?_
  · intro n
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hu : 0 ≤ 1 - x / 12 := by linarith [hx.2]
    have hd := (density_pos hs ht n).le
    rw [Real.norm_of_nonneg (mul_nonneg hd (pow_nonneg hu _))]
    exact mul_le_of_le_one_right hd (pow_le_one₀ hu (by linarith [hx.1]))
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (density_sum hs ht).summable
  · exact IntegrableOn.congr_fun hi (fun t ht => (density_sum hs ht).tsum_eq.symm) measurableSet_Ioi
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => density_series hs ht hx

theorem exists_walk_weights {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ HasSum a (12^s) ∧
      ∀ x ∈ Icc (0:ℝ) 12, HasSum (fun n => a n * (1 - x / 12)^(n+1)) (12^s - x^s) := by
  let c := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ s t 1)⁻¹
  let a (n : ℕ) := c * ∫ t in Ioi 0, density s n t
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 12) :
      HasSum (fun n => a n * (1 - x / 12)^(n+1)) (12^s - x^s) := by
    rw [Real.rpow_eq_const_mul_integral hs (by norm_num : (0:ℝ) ≤ 12),
      Real.rpow_eq_const_mul_integral hs hx.1, ← mul_sub]
    simpa only [a, mul_assoc] using (series_integral hs hx).mul_left c
  refine ⟨a, fun n => mul_pos (inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hs))
    (density_integral_pos hs n), ?_, h⟩
  simpa [Real.zero_rpow hs.1.ne'] using h 0 (by norm_num)

end
end ConformalQFT.Lattice
