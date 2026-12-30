import ConformalQFT.SusceptibilityBound
import ConformalPhi4.Determined

/-! Divergence of susceptibility at a non-Gaussian scaling limit below dimension
`3/2`. Only weak convergence of the rescaled fields is needed. -/

open MeasureTheory ConformalPhi4 Filter Topology
open scoped BoundedContinuousFunction

namespace ConformalQFT.Lattice
namespace Susceptibility

private lemma compact_zero {π : State} [IsProbabilityMeasure π] {ν : Law}
    [IsProbabilityMeasure ν] {Δ : ℝ} (hd : Δ < 3/2)
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (hw : ScalingLimit Δ π ν) (hχ : Summable (pair π))
    (f : Test) (hf : HasCompactSupport f) : ∀ᵐ φ ∂ν, φ f = 0 := by
  obtain ⟨X,hX,hw⟩ := hw
  obtain ⟨C,hC⟩ := field_bound (Δ := Δ) hs hp hχ X (fun Λ hΛ => (hX Λ hΛ).2) f hf
  let G : Config →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun φ => min 1 ((φ f)^2)) (continuous_const.min ((FieldBorel.cont_ev f).pow 2)) 1
    (fun φ => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
      exact min_le_left _ _)
  have hG (φ : Config) : 0 ≤ G φ := le_min zero_le_one (sq_nonneg _)
  have hlim : Tendsto (fun Λ : ℝ => C * Λ^(-(3-2*Δ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < 3-2*Δ)).const_mul C
  have hzero : ∫ φ, G φ ∂ν = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto (hw G) hlim ?_) (integral_nonneg hG)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
    have hm := (hX Λ (zero_lt_one.trans_le hΛ)).1
    obtain ⟨hi,hb⟩ := hC Λ hΛ
    rw [integral_map hm.aemeasurable G.continuous.aestronglyMeasurable]
    exact (integral_mono_of_nonneg (ae_of_all _ fun σ => hG (X Λ σ)) hi
      (ae_of_all _ fun σ => min_le_right _ _)).trans hb
  have he := (integral_eq_zero_iff_of_nonneg hG (G.integrable ν)).mp hzero
  filter_upwards [he] with φ hφ
  change min 1 ((φ f)^2) = 0 at hφ
  by_contra h
  exact (lt_min zero_lt_one (sq_pos_of_ne_zero h)).ne' hφ

end Susceptibility

/-- A summable two-point function would force every marginal in the scaling
limit to be the Gaussian of mean and variance zero. -/
theorem infinite_susceptibility {π : State} [IsProbabilityMeasure π] {ν : Law}
    [IsProbabilityMeasure ν] {Δ : ℝ} (hd : Δ < 3/2)
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (hw : ScalingLimit Δ π ν) (hn : NonGaussian ν) :
    ¬ Summable (pair π) := by
  intro hχ
  obtain ⟨f, hf⟩ := hn
  obtain ⟨g, hg, hlim⟩ := Determined.exists_cs_seq f
  have he : (fun φ : Config => φ f) =ᵐ[ν] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_all_iff.mpr fun j =>
      Susceptibility.compact_zero hd hs hp hw hχ (g j) (hg j)] with φ hφ
    exact tendsto_nhds_unique (hlim φ) (tendsto_const_nhds.congr fun j => (hφ j).symm)
  apply hf 0 0
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul,
    ProbabilityTheory.gaussianReal_zero_var]

end ConformalQFT.Lattice
