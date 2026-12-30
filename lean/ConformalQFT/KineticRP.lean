import ConformalQFT.KineticRPResolvent

/-! Reflection positivity of the off-diagonal part of the negative fractional
lattice Laplacian by its Stieltjes representation. -/

namespace ConformalQFT.Lattice
open Set MeasureTheory ConformalPhi4
open scoped Real
noncomputable section

namespace TimeResolvent

private def integrand (s : ℝ) (z : Site) (r : ℝ) (p : R3) :=
  -(Real.rpowIntegrand₀₁ s r (symbol p) * harmonic z p)

/-- The bound at symbol value 12 dominates the whole integrand, including
arbitrarily near zero frequency. -/
private lemma integrand_integrable {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : Site) :
    Integrable (Function.uncurry (integrand s z))
      ((volume.restrict (Ioi 0)).prod (volume.restrict zone)) := by
  have : IsFiniteMeasure (volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_ne_top
  have h := Real.integrableOn_rpowIntegrand₀₁_Ioi hs (by norm_num : (0 : ℝ) ≤ 12)
  refine (Integrable.comp_fst h (volume.restrict zone)).mono' ?_ ?_
  · have hsym := symbol_continuous.measurable
    have hh := (harmonic_continuous z).measurable
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry integrand Real.rpowIntegrand₀₁
    fun_prop
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with u hu
    have hr : 0 ≤ u.1 := le_of_lt hu
    obtain ⟨h₀, h₁⟩ := symbol_bounds u.2
    change ‖integrand s z u.1 u.2‖ ≤ Real.rpowIntegrand₀₁ s u.1 12
    rw [integrand, norm_neg, norm_mul, Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hs.1 hr h₀)]
    exact (mul_le_of_le_one_right (Real.rpowIntegrand₀₁_nonneg hs.1 hr h₀)
      (Real.abs_cos_le_one _)).trans
      (Real.rpowIntegrand₀₁_monotoneOn hs hr h₀ (by norm_num : (12 : ℝ) ∈ Ici 0) h₁)

/-- The constant part vanishes by orthogonality for `z ≠ 0`. We split the
two terms only at fixed positive mass, before integrating over masses. -/
private lemma off_diagonal (s : ℝ) {z : Site} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    (∫ p in zone, integrand s z r p) = r^s * ∫ p in zone, resolvent r z p := by
  have hi : IntegrableOn (harmonic z) zone :=
    (harmonic_continuous z).continuousOn.integrableOn_compact zone_compact
  have he (p : R3) : integrand s z r p =
      r^s * (resolvent r z p - r⁻¹ * harmonic z p) := by
    unfold integrand resolvent Real.rpowIntegrand₀₁
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub (resolvent_integrable hr z) (Integrable.const_mul hi _),
    integral_const_mul, integral_harmonic, if_neg hz, mul_zero, sub_zero]

private def weight (s : ℝ) :=
  (∫ r in Ioi 0, Real.rpowIntegrand₀₁ s r 1)⁻¹ / (2 * π)^3

private lemma weight_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < weight s :=
  div_pos (inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hs)) (by positivity)

private lemma representation {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : Site} (hz : z ≠ 0) :
    coupling s z = weight s * ∫ r in Ioi 0, ∫ p in zone, integrand s z r p := by
  have h (p : R3) : (∫ r in Ioi 0, integrand s z r p) =
      -((∫ r in Ioi 0, Real.rpowIntegrand₀₁ s r 1) * ((symbol p)^s * harmonic z p)) := by
    unfold integrand
    rw [integral_neg, integral_mul_const,
      Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hs (symbol_bounds p).1]
    ring
  rw [integral_integral_swap (integrand_integrable hs z)]
  simp_rw [h]
  rw [integral_neg, integral_const_mul, coupling, if_neg hz, kinetic, weight]
  unfold harmonic
  have hne := (Real.integral_rpowIntegrand₀₁_one_pos hs).ne'
  field_simp

lemma separated {x y : Site} (hx : 0 < x 0) (hy : 0 < y 0) : mirror x - y ≠ 0 := by
  intro he
  have h := congrFun (sub_eq_zero.mp he) 0
  simp only [mirror, if_true] at h
  omega

end TimeResolvent

open TimeResolvent

/-- Site reflection positivity for the fractional ferromagnetic couplings.
The open half-space keeps every reflected pair off the diagonal. -/
theorem mirror_positive {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {ι : Type} [Fintype ι]
    (x : ι → Site) (hx : ∀ i, 0 < x i 0) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * coupling s (mirror (x i) - x j) := by
  let z := fun i j => mirror (x i) - x j
  have hz (i j) : z i j ≠ 0 := separated (hx i) (hx j)
  let F (i j : ι) (r : ℝ) := ∫ p in zone, integrand s (z i j) r p
  have hi (i j) : IntegrableOn (F i j) (Ioi 0) :=
    (integrand_integrable hs (z i j)).integral_prod_left
  have hpos : 0 ≤ ∑ i, ∑ j, a i * a j * ∫ r in Ioi 0, F i j r := by
    refine integrate F a hi (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have h := mul_nonneg (Real.rpow_nonneg (le_of_lt hr) s) (positive hr x hx a)
    unfold F
    simp_rw [fun i j => off_diagonal s (hz i j) hr, mul_left_comm (a _ * a _) (r ^ s),
      ← Finset.mul_sum]
    exact h
  have he (i j) : a i * a j * coupling s (mirror (x i) - x j) =
      weight s * (a i * a j * ∫ r in Ioi 0, F i j r) := by
    rw [representation hs (separated (hx i) (hx j)), mul_left_comm]
  simp_rw [he, ← Finset.mul_sum]
  exact mul_nonneg (weight_pos hs).le hpos

end
end ConformalQFT.Lattice
