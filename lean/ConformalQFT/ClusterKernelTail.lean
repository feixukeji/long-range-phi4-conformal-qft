import ConformalQFT.ClusterKernelShift

/-! On the complementary region the shift is controlled by the input norm.
An extra power of Schwartz decay then makes the whole contribution vanish. -/

open ConformalPhi4 MeasureTheory Filter Topology Set
namespace ConformalQFT.ClusterKernel
open KernelRP
open private Tempered.weighted_integrable from ConformalQFT.Tempered
noncomputable section

variable {n m : ℕ} {ν : Law} {S : Moments}

def tailPart (S : Moments) (f : Kernel n) (g : Kernel m) (a : R3) :=
  (region n m a)ᶜ.indicator (integrand S f g a)

private lemma joint_decay (f : Kernel n) (g : Kernel m) (d : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ z : Pair n m, (1 + ‖z‖)^d * ‖f z.1 * g z.2‖ ≤ C := by
  obtain ⟨A,hA,hf⟩ := decay f d
  obtain ⟨B,hB,hg⟩ := decay g d
  refine ⟨A*B, by positivity, fun z => ?_⟩
  have h : 1 + ‖z‖ ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖) := by
    have h' : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h d)
    (by positivity)).trans ?_
  rw [mul_pow, mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (by positivity) hA

private lemma tail_decay (f : Kernel n) (g : Kernel m) (d : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ a : R3, ∀ z : Pair n m, z ∉ region n m a →
      ‖f z.1 * g z.2‖ ≤ C / (1 + ‖a‖) * ((1 + ‖shifted a z‖)^d)⁻¹ := by
  obtain ⟨B,hB,h⟩ := joint_decay f g (d+1)
  refine ⟨2 * 3^d * B, by positivity, fun a z hz => ?_⟩
  have hlt : ‖a‖ < 2 * ‖z‖ + 1 := lt_of_not_ge hz
  have h₁ : 1 + ‖a‖ ≤ 2 * (1 + ‖z‖) := by linarith
  have h₂ : 1 + ‖shifted a z‖ ≤ 3 * (1 + ‖z‖) := by linarith [shifted_norm a z]
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity), le_div_iff₀' (by positivity)]
  calc
    _ ≤ (2 * (1 + ‖z‖)) * ((3 * (1 + ‖z‖))^d * ‖f z.1 * g z.2‖) := by gcongr
    _ = 2 * 3^d * ((1 + ‖z‖)^(d+1) * ‖f z.1 * g z.2‖) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h z) (by positivity)

theorem tail_limit (hs : HasPointwiseCorrelations ν S) (f : Kernel n) (g : Kernel m) :
    (∀ a, Integrable (tailPart S f g a)) ∧
    Tendsto (fun a => ∫ z, tailPart S f g a z) (cocompact R3) (𝓝 0) := by
  obtain ⟨d, hd⟩ := Tempered.weighted_integrable hs (n+m)
  let W (x : Tuples (n+m)) := ((1 + ‖x‖)^d)⁻¹ * ‖S (n+m) x‖
  have hW : Integrable W := hd
  obtain ⟨C,hC,hc⟩ := tail_decay f g d
  let D (a : R3) (z : Pair n m) := C / (1 + ‖a‖) * W (shifted a z)
  have hi (a : R3) : Integrable (D a) :=
    ((preserves a).integrable_comp_of_integrable hW).const_mul _
  have hle (a : R3) (z : Pair n m) : ‖tailPart S f g a z‖ ≤ D a z := by
    unfold tailPart D W
    by_cases hz : z ∈ region n m a
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hz), norm_zero]
      positivity
    rw [indicator_of_mem (mem_compl hz), integrand, norm_mul, Complex.norm_real,
      ← mul_assoc (C / (1 + ‖a‖))]
    exact mul_le_mul_of_nonneg_right (hc a z hz) (norm_nonneg _)
  refine ⟨fun a => (hi a).mono'
    ((integrand_meas hs f g a).indicator (region_meas n m a).compl) (ae_of_all _ (hle a)), ?_⟩
  have he (a) : ∫ z, D a z = C / (1 + ‖a‖) * ∫ x, W x := by
    have hp := preserves (n := n) (m := m) a
    have hm : AEStronglyMeasurable W
        (Measure.map (shifted (n := n) (m := m) a) volume) := by
      rw [hp.map_eq]; exact hW.aestronglyMeasurable
    have heq := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at heq
    unfold D
    rw [integral_const_mul, heq]
  refine squeeze_zero_norm (fun a =>
    (norm_integral_le_of_norm_le (hi a) (ae_of_all _ (hle a))).trans_eq (he a)) ?_
  have ht : Tendsto (fun a : R3 => C / (1 + ‖a‖)) (cocompact R3) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_norm_cocompact_atTop)
  simpa only [zero_mul] using ht.mul_const (∫ x, W x)

end
end ConformalQFT.ClusterKernel
