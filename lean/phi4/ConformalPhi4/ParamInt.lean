/-
对涨落场积分与沿直线求导交换（二阶）。
-/
import ConformalPhi4.Jet
import Mathlib.Analysis.Calculus.ParametricIntegral

open Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Jet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- 参数导数的可测性。 -/
lemma measurable_deriv_param {g : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => g ω t) (t : ℝ)
    (hd : ∀ ω, DifferentiableAt ℝ (g ω) t) : Measurable fun ω => deriv (g ω) t := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact this.ne'
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω =>
    ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ • (g ω (t + 1 / ((n : ℝ) + 1)) - g ω t)) (fun n => ?_) ?_
  · have h2 : Measurable fun ω => g ω (t + 1 / ((n : ℝ) + 1)) - g ω t := (hm _).sub (hm t)
    exact h2.const_smul (((1 : ℝ) / ((n : ℝ) + 1))⁻¹)
  · refine tendsto_pi_nhds.2 fun ω => ?_
    exact ((hasDerivAt_iff_tendsto_slope_zero.1 (hd ω).hasDerivAt).comp h1)

/-- **积分号下求二阶导数。** -/
theorem d2at_integral {g : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => g ω t)
    (hd : ∀ ω t, D2at (g ω) t)
    (hb : ∀ t₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ t ∈ Metric.ball t₀ 1, J (g ω) t ≤ b ω) (t : ℝ) :
    D2at (fun s => ∫ ω, g ω s ∂μ) t ∧
      deriv (fun s => ∫ ω, g ω s ∂μ) t = ∫ ω, deriv (g ω) t ∂μ ∧
      deriv (deriv fun s => ∫ ω, g ω s ∂μ) t = ∫ ω, deriv (deriv (g ω)) t ∂μ := by
  have hm1 : ∀ t, Measurable fun ω => deriv (g ω) t := fun t =>
    measurable_deriv_param hm t fun ω => (hd ω t).diff
  have hm2 : ∀ t, Measurable fun ω => deriv (deriv (g ω)) t := fun t =>
    measurable_deriv_param hm1 t fun ω => (hd ω t).2
  have hball : ∀ t : ℝ, Metric.ball t 1 ∈ 𝓝 t := fun t => Metric.ball_mem_nhds t one_pos
  have hself : ∀ t : ℝ, t ∈ Metric.ball t 1 := fun t => Metric.mem_ball_self one_pos
  have h1 : ∀ t, HasDerivAt (fun s => ∫ ω, g ω s ∂μ) (∫ ω, deriv (g ω) t ∂μ) t := by
    intro t
    obtain ⟨b, hbi, hb⟩ := hb t
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s ω => g ω s)
      (F' := fun s ω => deriv (g ω) s) (bound := b) (hball t)
      (Eventually.of_forall fun s => (hm s).aestronglyMeasurable) ?_
      (hm1 t).aestronglyMeasurable (Eventually.of_forall fun ω s hs => ?_) hbi
      (Eventually.of_forall fun ω s _ => (hd ω s).diff.hasDerivAt)).2
    · exact hbi.mono' (hm t).aestronglyMeasurable
        (Eventually.of_forall fun ω => (norm_le_J _ _).trans (hb ω t (hself t)))
    · exact (norm_deriv_le_J _ _).trans (hb ω s hs)
  have h2 : deriv (fun s => ∫ ω, g ω s ∂μ) = fun s => ∫ ω, deriv (g ω) s ∂μ :=
    funext fun s => (h1 s).deriv
  have h3 : HasDerivAt (fun s => ∫ ω, deriv (g ω) s ∂μ) (∫ ω, deriv (deriv (g ω)) t ∂μ) t := by
    obtain ⟨b, hbi, hb⟩ := hb t
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s ω => deriv (g ω) s)
      (F' := fun s ω => deriv (deriv (g ω)) s) (bound := fun ω => 2 * b ω) (hball t)
      (Eventually.of_forall fun s => (hm1 s).aestronglyMeasurable) ?_
      (hm2 t).aestronglyMeasurable (Eventually.of_forall fun ω s hs => ?_) (hbi.const_mul 2)
      (Eventually.of_forall fun ω s _ => (hd ω s).2.hasDerivAt)).2
    · exact hbi.mono' (hm1 t).aestronglyMeasurable
        (Eventually.of_forall fun ω => (norm_deriv_le_J _ _).trans (hb ω t (hself t)))
    · exact (norm_deriv2_le_J _ _).trans (mul_le_mul_of_nonneg_left (hb ω s hs) (by norm_num))
  exact ⟨⟨Eventually.of_forall fun s => (h1 s).differentiableAt, by rw [h2]; exact h3.differentiableAt⟩,
    (h1 t).deriv, by rw [h2]; exact h3.deriv⟩

/-- 积分的射流不超过射流的界的积分。 -/
theorem J_integral_le {g : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => g ω t)
    (hd : ∀ ω t, D2at (g ω) t)
    (hb : ∀ t₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ t ∈ Metric.ball t₀ 1, J (g ω) t ≤ b ω) (t : ℝ)
    {B : Ω → ℝ} (hB : Integrable B μ) (hgB : ∀ ω, J (g ω) t ≤ B ω) :
    J (fun s => ∫ ω, g ω s ∂μ) t ≤ ∫ ω, B ω ∂μ := by
  obtain ⟨_, h1, h2⟩ := d2at_integral hm hd hb t
  have hm1 : ∀ t, Measurable fun ω => deriv (g ω) t := fun t =>
    measurable_deriv_param hm t fun ω => (hd ω t).diff
  have hm2 : ∀ t, Measurable fun ω => deriv (deriv (g ω)) t := fun t =>
    measurable_deriv_param hm1 t fun ω => (hd ω t).2
  have i0 : Integrable (fun ω => ‖g ω t‖) μ :=
    (hB.mono' (hm t).aestronglyMeasurable
      (Eventually.of_forall fun ω => (norm_le_J _ _).trans (hgB ω))).norm
  have i1 : Integrable (fun ω => ‖deriv (g ω) t‖) μ :=
    (hB.mono' (hm1 t).aestronglyMeasurable
      (Eventually.of_forall fun ω => (norm_deriv_le_J _ _).trans (hgB ω))).norm
  have i2 : Integrable (fun ω => ‖deriv (deriv (g ω)) t‖ / 2) μ :=
    (((hB.const_mul 2).mono' (hm2 t).aestronglyMeasurable
      (Eventually.of_forall fun ω => (norm_deriv2_le_J _ _).trans
        (mul_le_mul_of_nonneg_left (hgB ω) (by norm_num)))).norm).div_const 2
  have i01 : Integrable (fun ω => ‖g ω t‖ + ‖deriv (g ω) t‖) μ := i0.add i1
  rw [J, h1, h2]
  have h3 := norm_integral_le_integral_norm (μ := μ) (fun ω => g ω t)
  have h4 := norm_integral_le_integral_norm (μ := μ) (fun ω => deriv (g ω) t)
  have h5 := norm_integral_le_integral_norm (μ := μ) (fun ω => deriv (deriv (g ω)) t)
  calc _ ≤ (∫ ω, ‖g ω t‖ ∂μ) + (∫ ω, ‖deriv (g ω) t‖ ∂μ) + ∫ ω, ‖deriv (deriv (g ω)) t‖ / 2 ∂μ := by
        rw [integral_div]; linarith
    _ = ∫ ω, J (g ω) t ∂μ := by
        rw [← integral_add i0 i1, ← integral_add i01 i2]; rfl
    _ ≤ _ := integral_mono (i01.add i2) hB hgB

end Jet

end ConformalPhi4
