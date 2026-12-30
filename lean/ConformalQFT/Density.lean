import ConformalQFT.DensitySpan

/-! Extension of reflection positivity from characters to the completed side σ-algebra. -/

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace ConformalQFT
namespace Density

/-- Composition by a measure-preserving map acts isometrically on L².
Consequently the vectors with nonnegative reflected form constitute a closed set. -/
theorem reflection_of_approx {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω → Ω} (hi : MeasurePreserving θ μ μ) {F : Ω → ℂ} (hF : MemLp F 2 μ)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ G : Ω → ℂ, MemLp G 2 μ ∧
      eLpNorm (F - G) 2 μ < ENNReal.ofReal δ ∧
      (∫ ω, conj (G (θ ω)) * G ω ∂μ).im = 0 ∧ 0 ≤ (∫ ω, conj (G (θ ω)) * G ω ∂μ).re) :
    (∫ ω, conj (F (θ ω)) * F ω ∂μ).im = 0 ∧ 0 ≤ (∫ ω, conj (F (θ ω)) * F ω ∂μ).re := by
  let Q : Lp ℂ 2 μ → ℂ := fun x => ⟪Lp.compMeasurePreserving θ hi x, x⟫_ℂ
  have hQ : Continuous Q :=
    (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) hi).continuous.inner continuous_id
  have he {G : Ω → ℂ} (hG : MemLp G 2 μ) :
      Q (hG.toLp G) = ∫ ω, conj (G (θ ω)) * G ω ∂μ := by
    unfold Q
    rw [Lp.toLp_compMeasurePreserving, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hG.comp_measurePreserving hi).coeFn_toLp, hG.coeFn_toLp] with ω h₁ h₂
    rw [RCLike.inner_apply', h₁, h₂]
    rfl
  let S := {x | (Q x).im = 0 ∧ 0 ≤ (Q x).re}
  have hS : IsClosed S :=
    (isClosed_eq (Complex.continuous_im.comp hQ) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hQ))
  rw [← he hF]
  change hF.toLp F ∈ S
  apply hS.closure_subset
  refine Metric.mem_closure_iff.mpr fun δ hd => ?_
  obtain ⟨G, hG, hδ, hp⟩ := ha δ hd
  refine ⟨hG.toLp G, ?_, ?_⟩
  · simpa only [S, mem_ofPred_eq, he hG] using hp
  · rwa [← Lp.edist_toLp_toLp _ _ hF hG, edist_dist, ENNReal.ofReal_lt_ofReal_iff hd] at hδ

/-- A version for arbitrary coordinates, including finite-volume fields.
The observable need only have a measurable representative on the side. -/
theorem reflection_of_polynomials {Ω ι : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    {θ : Ω → Ω} (hi : MeasurePreserving θ μ μ)
    (hp : ∀ (n : ℕ) (a : Fin n → ℂ) (k : ℕ) (i : Fin k → ι) (t : Fin n → Fin k → ℝ),
      let G := polynomial X a i t
      (∫ ω, conj (G (θ ω)) * G ω ∂μ).im = 0 ∧ 0 ≤ (∫ ω, conj (G (θ ω)) * G ω ∂μ).re)
    {F : Ω → ℂ} (hF : MemLp F 2 μ)
    (hf : ∃ G : Ω → ℂ,
      Measurable[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi] G ∧ F =ᵐ[μ] G) :
    (∫ ω, conj (F (θ ω)) * F ω ∂μ).im = 0 ∧ 0 ≤ (∫ ω, conj (F (θ ω)) * F ω ∂μ).re := by
  obtain ⟨G, hmG, he⟩ := hf
  refine reflection_of_approx hi hF fun δ hd => ?_
  obtain ⟨n, a, k, i, t, ht⟩ := character_density μ X hm G (hF.ae_eq he) hmG δ hd
  let P := polynomial X a i t
  refine ⟨P, ?_, ?_, hp n a k i t⟩
  · unfold P polynomial
    refine memLp_finsetSum _ fun j _ => MemLp.const_mul ?_ _
    refine MemLp.of_bound ?_ 1 (ae_of_all _ fun _ => (norm_phase _).le)
    unfold phase
    fun_prop
  · rw [eLpNorm_congr_ae (he.sub (ae_eq_refl P))]
    exact ht

private lemma inside_sum {U : Set ConformalPhi4.R3} {k : ℕ} (i : Fin k → LocalTest U)
    (t : Fin k → ℝ) : Inside U (∑ l, t l • (i l).val) := by
  refine Finset.sum_induction _ (Inside U) ?_ ?_ ?_
  · intro f g hf hg
    exact ⟨hf.1.add hg.1, (tsupport_add f g).trans (union_subset hf.2 hg.2)⟩
  · exact ⟨HasCompactSupport.zero, by simp⟩
  · intro l _
    exact ⟨HasCompactSupport.smul_left (f := fun _ => t l) (i l).property.1,
      (tsupport_smul_subset_right (fun _ => t l) (i l).val).trans (i l).property.2⟩

end Density

/-- Reflection positivity on all local L² observables follows from invariance
and positivity on finite sums of the local characters. -/
theorem reflection_of_characters (ν : Law) [IsProbabilityMeasure ν]
    (hi : ∀ H : Plane, MeasurePreserving H.reflect ν ν)
    (hc : ∀ H : Plane, CharacterPositive ν H) : ReflectionPositive ν := by
  intro H F hF hf
  let X := fun (f : LocalTest H.side) (φ : Config) => φ f.val
  have hm (f : LocalTest H.side) : Measurable (X f) :=
    (show Continuous (X f) from WeakBilin.eval_continuous _ f.val).measurable
  refine Density.reflection_of_polynomials X hm (hi H) ?_ hF hf
  intro n a k i t
  let f : Fin n → LocalTest H.side :=
    fun j => ⟨∑ l, t j l • (i l).val, Density.inside_sum i (t j)⟩
  have he : Density.polynomial X a i t = fun φ => ∑ j, a j * character (f j).val φ := by
    funext φ
    simp only [Density.polynomial, Density.phase, character, f, X, map_sum, map_smul, smul_eq_mul]
  rw [he]
  exact hc H n f a

end ConformalQFT
