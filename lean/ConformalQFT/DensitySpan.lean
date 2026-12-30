import ConformalQFT.DensityFourier
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-! L² approximation by finite sums of characters with a common list of coordinates. -/

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace ConformalQFT
namespace Density

noncomputable section

variable {Ω ι : Type} {X : ι → Ω → ℝ}

/-- A finite family of vectors in a span uses just one finite list of generators.
The list may be empty, including when the generator type is empty. -/
private lemma common_generators {K E J : Type} [Field K] [AddCommGroup E] [Module K E]
    [Finite J] (v : ι → E) (u : J → E)
    (hu : ∀ j, u j ∈ Submodule.span K (range v)) :
    ∃ (k : ℕ) (i : Fin k → ι) (a : J → Fin k → K),
      ∀ j, ∑ l, a j l • v (i l) = u j := by
  classical
  have h : ((finite_range u).toFinset : Set E) ⊆ Submodule.span K (range v) := by
    rw [Finite.coe_toFinset]
    exact range_subset_iff.mpr hu
  obtain ⟨s, hs, hs'⟩ := Submodule.subset_span_finite_of_subset_span h
  rw [Finite.coe_toFinset] at hs'
  choose f hf using fun x : s => hs x.property
  let i : Fin s.card → ι := fun l => f (s.equivFin.symm l)
  have hi : (s : Set E) ⊆ range (fun l => v (i l)) := by
    intro x hx
    refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    simp only [i, Equiv.symm_apply_apply, hf]
  have hv (j : J) : u j ∈ Submodule.span K (range (fun l => v (i l))) :=
    Submodule.span_mono hi (hs' (mem_range_self j))
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (hv j)
  exact ⟨_, i, a, ha⟩

variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma dense_span (hm : ∀ i, Measurable (X i))
    (hgen : m ≤ MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi)
    (v : Submodule.span ℝ (range X) → Lp ℂ 2 μ)
    (hv : ∀ u, v u =ᵐ[μ] fun ω => phase (u.val ω)) :
    (Submodule.span ℂ (range v)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  apply Lp.ext
  refine (complex_ae_zero hm hgen ((Lp.memLp g).integrable (by norm_num)) ?_).trans
    (Lp.coeFn_zero _ _ _).symm
  intro u hu
  let w : Submodule.span ℝ (range X) := ⟨-u, Submodule.neg_mem _ hu⟩
  have he : ⟪v w, g⟫_ℂ = 0 := hg (v w) (Submodule.subset_span (mem_range_self w))
  rw [L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hv w] with ω hω
  simp only [RCLike.inner_apply, hω, w, Pi.neg_apply, conj_phase, neg_neg]

/-- A trigonometric polynomial in finitely many coordinates of `X`. -/
def polynomial {n k : ℕ} (X : ι → Ω → ℝ) (a : Fin n → ℂ) (i : Fin k → ι)
    (t : Fin n → Fin k → ℝ) (ω : Ω) : ℂ :=
  ∑ j, a j * phase (∑ l, t j l * X (i l) ω)

lemma measurable_polynomial (hm : ∀ i, Measurable (X i))
    {n k : ℕ} (a : Fin n → ℂ) (i : Fin k → ι) (t : Fin n → Fin k → ℝ) :
    Measurable (polynomial X a i t) := by
  unfold polynomial phase
  fun_prop

private lemma approx_generated (hm : ∀ i, Measurable (X i))
    (hgen : m ≤ MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi)
    {F : Ω → ℂ} (hF : MemLp F 2 μ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (k : ℕ) (i : Fin k → ι) (t : Fin n → Fin k → ℝ),
      eLpNorm (F - polynomial X a i t) 2 μ < ENNReal.ofReal δ := by
  let U := Submodule.span ℝ (range X)
  have hmem (u : U) : MemLp (fun ω => phase (u.val ω)) 2 μ :=
    MemLp.of_bound (measurable_phase hm u.property).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_phase _).le)
  let v : U → Lp ℂ 2 μ := fun u => (hmem u).toLp _
  have hv (u : U) : v u =ᵐ[μ] fun ω => phase (u.val ω) := (hmem u).coeFn_toLp
  have hcl : hF.toLp F ∈ (Submodule.span ℂ (range v)).topologicalClosure := by
    rw [dense_span hm hgen v hv]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hcl
  obtain ⟨g, hg, hδ⟩ := EMetric.mem_closure_iff.mp hcl _ (ENNReal.ofReal_pos.mpr hd)
  obtain ⟨n, b, c, hc⟩ := common_generators v (fun _ : Unit => g) (K := ℂ) (fun _ => hg)
  let a := c ()
  obtain ⟨k, i, t, ht⟩ := common_generators X (fun j => (b j).val) (K := ℝ)
    (fun j => (b j).property)
  have hs (j : Fin n) : (a j • v (b j) : Lp ℂ 2 μ) =ᵐ[μ]
      fun ω => a j * phase (∑ l, t j l * X (i l) ω) := by
    filter_upwards [Lp.coeFn_smul (a j) (v (b j)), hv (b j)] with ω he hω
    simp only [he, Pi.smul_apply, hω, ← ht j, Finset.sum_apply, smul_eq_mul]
  have he : g =ᵐ[μ] polynomial X a i t := by
    rw [← hc ()]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr hs] with ω hω using Finset.sum_congr rfl fun j _ => hω j
  refine ⟨n, a, k, i, t, ?_⟩
  rw [Lp.edist_def, eLpNorm_congr_ae (hF.coeFn_toLp.sub he)] at hδ
  exact hδ

end
end Density

/-- The characters of finite real linear combinations of the coordinates are dense
in the L² space of the σ-algebra they generate, with no countability hypothesis. -/
theorem character_density {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (F : Ω → ℂ) (hF : MemLp F 2 μ)
    (hf : Measurable[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi] F)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (k : ℕ) (i : Fin k → ι) (t : Fin n → Fin k → ℝ),
      eLpNorm (fun ω => F ω - ∑ j, a j * Complex.exp (((∑ l, t j l * X (i l) ω : ℝ) : ℂ) * Complex.I)) 2 μ < ENNReal.ofReal δ := by
  have hle := (measurable_pi_lambda (fun ω i => X i ω) hm).comap_le
  let m := MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi
  have hm' (i : ι) : Measurable[m] (X i) :=
    (measurable_pi_apply i).comp (comap_measurable (fun ω i => X i ω))
  have hF' : MemLp F 2 (μ.trim hle) :=
    ⟨hf.aestronglyMeasurable, (eLpNorm_trim hle hf.stronglyMeasurable).trans_lt hF.2⟩
  obtain ⟨n, a, k, i, t, ht⟩ := Density.approx_generated hm' le_rfl hF' δ hd
  have h : Measurable[m] (F - Density.polynomial X a i t) :=
    hf.sub (Density.measurable_polynomial hm' a i t)
  rw [eLpNorm_trim hle h.stronglyMeasurable] at ht
  exact ⟨n, a, k, i, t, ht⟩

end ConformalQFT
