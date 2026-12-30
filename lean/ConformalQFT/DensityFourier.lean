import ConformalQFT.Definitions
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Uniqueness from characters of a generating family of real random variables. -/

open MeasureTheory Set
open scoped ComplexConjugate

namespace ConformalQFT.Density

noncomputable section

variable {Ω ι : Type} [m : MeasurableSpace Ω] {X : ι → Ω → ℝ}

def phase (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)

lemma norm_phase (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I r

lemma conj_phase (r : ℝ) : conj (phase r) = phase (-r) := by
  simp [phase, ← Complex.exp_conj]

lemma measurable_phase (hm : ∀ i, Measurable (X i))
    {u : Ω → ℝ} (hu : u ∈ Submodule.span ℝ (range X)) :
    Measurable fun ω => phase (u ω) := by
  have h : Measurable u := by
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hm i
    | zero => exact measurable_const
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul c _ _ ha => exact measurable_const.smul ha
  unfold phase
  fun_prop

/-- On the generated σ-algebra, matching all the phases gives identical
finite-dimensional distributions and hence identical measures. -/
private lemma ext_phase (hm : ∀ i, Measurable (X i))
    (hgen : m ≤ MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u ∈ Submodule.span ℝ (range X),
      ∫ ω, phase (u ω) ∂μ = ∫ ω, phase (u ω) ∂ν) : μ = ν := by
  classical
  let Y := fun ω i => X i ω
  have hY : Measurable Y := measurable_pi_lambda _ hm
  suffices he : μ.map Y = ν.map Y by
    ext A hA
    obtain ⟨B, hB, rfl⟩ := hgen A hA
    rw [← Measure.map_apply hY hB, he, Measure.map_apply hY hB]
  refine IsProjectiveLimit.unique (P := fun I => (μ.map Y).map I.restrict)
    (fun I => rfl) fun I => ?_
  change (ν.map Y).map I.restrict = (μ.map Y).map I.restrict
  have hI : Measurable (fun y : ι → ℝ => I.restrict y) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [Measure.map_map hI hY, Measure.map_map hI hY]
  refine Measure.ext_of_charFunDual ?_
  funext l
  let u : Ω → ℝ := ∑ i : I, l (Pi.single i 1) • X i
  have hu : u ∈ Submodule.span ℝ (range X) :=
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i.val))
  have key (ω : Ω) : l ((I.restrict ∘ Y) ω) = u ω := by
    have hy : (I.restrict ∘ Y) ω = ∑ i : I, X i ω • (Pi.single i 1 : I → ℝ) := by
      funext i
      simp [Function.comp, Finset.restrict, Y, Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum]
    simp only [u, Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have he (ρ : Measure Ω) : charFunDual (ρ.map (I.restrict ∘ Y)) l =
      ∫ ω, phase (u ω) ∂ρ := by
    rw [charFunDual_apply, integral_map (hI.comp hY).aemeasurable (by fun_prop)]
    simp only [key, phase]
  rw [he, he, h u hu]

variable {μ : Measure Ω}

private lemma integrable_phase_mul (hm : ∀ i, Measurable (X i))
    {u : Ω → ℝ} (hu : u ∈ Submodule.span ℝ (range X))
    {g : Ω → ℂ} (hg : Integrable g μ) :
    Integrable (fun ω => g ω * phase (u ω)) μ :=
  hg.mul_bdd (c := 1) (measurable_phase hm hu).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_phase _).le)

variable [IsFiniteMeasure μ]

private lemma real_ae_zero (hm : ∀ i, Measurable (X i))
    (hgen : m ≤ MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (h : ∀ u ∈ Submodule.span ℝ (range X),
      ∫ ω, (g ω : ℂ) * phase (u ω) ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hp := hg.aemeasurable.ennreal_ofReal
  have hn := hg.neg.aemeasurable.ennreal_ofReal
  have := isFiniteMeasure_withDensity_ofReal hg.2
  have := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hpn : μ.withDensity (fun ω => ENNReal.ofReal (g ω)) =
      μ.withDensity (fun ω => ENNReal.ofReal ((-g) ω)) := by
    refine ext_phase hm hgen fun u hu => ?_
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', Complex.real_smul, Pi.neg_apply]
    have hi {f : Ω → ℝ} (hf : Integrable f μ) :
        Integrable (fun ω => (f ω : ℂ) * phase (u ω)) μ :=
      integrable_phase_mul hm hu hf.ofReal
    rw [← sub_eq_zero, ← integral_sub (hi hg.pos_part) (hi hg.neg_part)]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h u hu)
    dsimp only
    rw [← sub_mul, ← Complex.ofReal_sub, show max (g ω) 0 - max (-g ω) 0 = g ω from
      posPart_sub_negPart (g ω)]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hp hn).mp hpn] with ω hω
  change g ω = 0
  have e : max (g ω) 0 = max (-g ω) 0 := congrArg ENNReal.toReal hω
  exact (posPart_sub_negPart (g ω)).symm.trans (sub_eq_zero.mpr e)

/-- Orthogonality to both `u` and `-u` separates the real and imaginary parts. -/
lemma complex_ae_zero (hm : ∀ i, Measurable (X i))
    (hgen : m ≤ MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi)
    {g : Ω → ℂ} (hg : Integrable g μ)
    (h : ∀ u ∈ Submodule.span ℝ (range X),
      ∫ ω, g ω * phase (u ω) ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hgc : Integrable (fun ω => conj (g ω)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have hc : ∀ u ∈ Submodule.span ℝ (range X), ∫ ω, conj (g ω) * phase (u ω) ∂μ = 0 := by
    intro u hu
    have e := congrArg conj (h (-u) (Submodule.neg_mem _ hu))
    simpa only [← integral_conj, map_mul, conj_phase, Pi.neg_apply, neg_neg, map_zero] using e
  have hr : (fun ω => (g ω).re) =ᵐ[μ] 0 := by
    refine real_ae_zero hm hgen hg.re fun u hu => ?_
    simp_rw [Complex.re_eq_add_conj, div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add (integrable_phase_mul hm hu hg)
      (integrable_phase_mul hm hu hgc), h u hu, hc u hu, add_zero, zero_div]
  have hi : (fun ω => (g ω).im) =ᵐ[μ] 0 := by
    refine real_ae_zero hm hgen hg.im fun u hu => ?_
    simp_rw [Complex.im_eq_sub_conj, div_mul_eq_mul_div, sub_mul]
    rw [integral_div, integral_sub (integrable_phase_mul hm hu hg)
      (integrable_phase_mul hm hu hgc), h u hu, hc u hu, sub_zero, zero_div]
  filter_upwards [hr, hi] with ω h₁ h₂ using Complex.ext h₁ h₂

end
end ConformalQFT.Density
