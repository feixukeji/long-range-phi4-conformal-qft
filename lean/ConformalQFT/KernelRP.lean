import ConformalQFT.OSDefinitions
import ConformalQFT.Tempered
import ConformalQFT.Affine
import ConformalQFT.KernelRPFinite

/-! OS E2 for general positive-time kernels. Pass from finite tensor interpolants
to the kernels by dominated convergence in each reflected configuration integral. -/

open MeasureTheory ConformalPhi4 Filter Topology
open scoped ComplexConjugate

namespace ConformalQFT
namespace KernelRP
open private Tempered.weighted_integrable from ConformalQFT.Tempered

private lemma decay_pair {n m : ℕ} (d : ℕ) (z : Tuples n × Tuples m)
    {a b C D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : (1 + ‖z.1‖)^d * a ≤ C) (hD : (1 + ‖z.2‖)^d * b ≤ D) :
    a * b ≤ C * D * ((1 + ‖glue z‖)^d)⁻¹ := by
  have h : 1 + ‖glue z‖ ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖) := by
    have h' := (norm_glue_le z).trans (max_le
      (le_add_of_nonneg_right (norm_nonneg z.2)) (le_add_of_nonneg_left (norm_nonneg z.1)))
    nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h d)
    (mul_nonneg ha hb)).trans ?_
  rw [mul_pow, mul_mul_mul_comm]
  exact mul_le_mul hC hD (by positivity) (le_trans (by positivity) hC)

lemma pair_limit {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    {n m : ℕ} (f : Kernel n) (g : Kernel m)
    (hf : ∀ x, ¬positiveTimes x → f x = 0) (hg : ∀ y, ¬positiveTimes y → g y = 0) :
    Tendsto (fun r => ∫ z, integrand S ((mesh r).approx f) ((mesh r).approx g) z)
      atTop (𝓝 (reflectedPair S f g)) := by
  obtain ⟨d, hd⟩ := Tempered.weighted_integrable hs (n+m)
  obtain ⟨C, -, hC⟩ := approx_bound f d
  obtain ⟨D, -, hD⟩ := approx_bound g d
  let W (z : Tuples n × Tuples m) :=
    ((1 + ‖glue z‖)^d)⁻¹ * ‖S (n+m) (glue z)‖
  have hw : Integrable W := (glue_preserves n m).integrable_comp_of_integrable hd
  refine tendsto_integral_of_dominated_convergence (F := fun r =>
    integrand S ((mesh r).approx f) ((mesh r).approx g)) (f := integrand S f g)
    (fun z => C * D * W z)
    (fun r => ((mesh r).observable_pair hi hs f g).1.aestronglyMeasurable)
    (hw.const_mul (C * D)) (fun r => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · simp only [integrand, W, norm_mul, Complex.norm_conj, Complex.norm_real]
    rw [← mul_assoc (C * D)]
    exact mul_le_mul_of_nonneg_right
      (decay_pair d z (norm_nonneg _) (norm_nonneg _) (hC r z.1) (hD r z.2)) (norm_nonneg _)
  · exact (((Complex.continuous_conj.tendsto _).comp (approx_limit f hf z.1)).mul
      (approx_limit g hg z.2)).mul_const _

end KernelRP

open KernelRP

/-- Half-space reflection positivity implies OS E2 on all positive-time Schwartz
kernels, including the constant summand in degree zero. -/
theorem kernel_positive {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hp : ReflectionPositive ν) : E2 S := by
  intro k n f hf
  let A := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}
  have hc : IsClosed A :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have ht := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    pair_limit hi hs (f i) (f j) (hf i) (hf j)
  exact hc.mem_of_tendsto ht (Eventually.of_forall fun r => (mesh r).positive hi hs hp k n f)

end ConformalQFT
