import ConformalQFT.SpinBoundFourth
import ConformalQFT.SpinBoundLimit

/-! Pair correlations in the free state and the one-point function in the
plus state, including monotonicity through both orders of limits. -/

namespace ConformalQFT.Lattice

open MeasureTheory Set Filter Topology

variable {s g m m' : ℝ}

private lemma finite_fourth_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (E : Finset Site) (x : Site) : Integrable (fun σ => σ x ^ 4) (finiteLaw s g m h E) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Griffiths.law_integrable hs hg m h E (fun _ : Fin 4 => x)

private lemma pair_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) :
    ∃ C : ℝ, ∀ (E : Finset Site) (z : Site),
      SecondBound (fun σ => σ 0 * σ z) C (finiteLaw s g m 0 E) := by
  obtain ⟨C, _, hC⟩ := fourth_bound hs hg m
  refine ⟨C+C, fun E z => ?_⟩
  have h₀ := finite_fourth_int hs hg m 0 E 0
  have hz := finite_fourth_int hs hg m 0 E z
  have hle (σ : Spin) : (σ 0 * σ z)^2 ≤ σ 0 ^ 4 + σ z ^ 4 := by
    nlinarith [sq_nonneg ((σ 0)^2 - (σ z)^2), sq_nonneg (σ 0 * σ z)]
  have hi : Integrable (fun σ => (σ 0 * σ z)^2) (finiteLaw s g m 0 E) := by
    refine (h₀.add hz).mono' (by fun_prop) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle σ
  refine ⟨Griffiths.law_probability hs hg m 0 E, hi, (integral_mono hi (h₀.add hz) hle).trans ?_⟩
  have hb := hC 0 (by norm_num) E
  simp only [Pi.add_apply, integral_add h₀ hz]
  exact add_le_add (hb 0) (hb z)

lemma free_pair_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {π : State} (hp : Free s g m π)
    (z : Site) : Integrable (fun σ => σ 0 * σ z) π ∧
      Tendsto (fun n => pair (finiteLaw s g m 0 (cube n)) z) atTop (𝓝 (pair π z)) := by
  obtain ⟨C, hC⟩ := pair_bound hs hg m
  have hb : ∀ᶠ n in atTop, SecondBound (fun σ => σ 0 * σ z) C (finiteLaw s g m 0 (cube n)) :=
    Eventually.of_forall fun n => hC (cube n) z
  have hc : Continuous (fun σ : Spin => σ 0 * σ z) := by fun_prop
  exact ⟨(SecondBound.of_limit hp hc hb).integrable hc, SecondBound.tendsto hp hc hb⟩

theorem free_pairs {s g m : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    {π : State} (hp : Free s g m π) : PairMoments π := by
  intro z
  obtain ⟨hi, ht⟩ := free_pair_limit hs hg hp z
  refine ⟨hi, ge_of_tendsto ht (Eventually.of_forall fun n => ?_)⟩
  simpa [pair, Fin.prod_univ_two] using
    ((finite_correlation (m := m) hs hg (le_refl 0) (cube n)).2 2 ![0,z]).2

theorem free_monotone {s g m m' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hm : m ≤ m')
    {π π' : State} (hp : Free s g m π) (hp' : Free s g m' π') : ∀ z, pair π' z ≤ pair π z := by
  intro z
  refine le_of_tendsto_of_tendsto (free_pair_limit hs hg hp' z).2 (free_pair_limit hs hg hp z).2
    (Eventually.of_forall fun n => ?_)
  simpa [pair, Fin.prod_univ_two] using mass_monotone hs hg (le_refl 0) hm (cube n) 2 ![0,z]

private lemma mean_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) :
    ∃ C : ℝ, ∀ h ∈ Icc (0:ℝ) 1, ∀ E : Finset Site,
      SecondBound (fun σ => σ 0) C (finiteLaw s g m h E) := by
  obtain ⟨C, _, hC⟩ := fourth_bound hs hg m
  refine ⟨1+C, fun h hh E => ?_⟩
  have hp := Griffiths.law_probability hs hg m h E
  have hi : Integrable (fun σ => σ 0 ^ 2) (finiteLaw s g m h E) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Griffiths.law_integrable hs hg m h E (fun _ : Fin 2 => 0)
  have h₄ := finite_fourth_int hs hg m h E 0
  have h₁ : Integrable (fun _ => (1:ℝ)) (finiteLaw s g m h E) := integrable_const _
  refine ⟨hp, hi, (integral_mono hi (h₁.add h₄) ?_).trans ?_⟩
  · intro σ
    change σ 0 ^ 2 ≤ 1 + σ 0 ^ 4
    nlinarith [sq_nonneg ((σ 0)^2 - 1)]
  · simp only [Pi.add_apply, integral_add h₁ h₄, integral_const]
    simpa using hC h hh E 0

lemma field_mean_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    {π : State} (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π) :
    Tendsto (fun n => ∫ σ, σ 0 ∂finiteLaw s g m h (cube n)) atTop (𝓝 (∫ σ, σ 0 ∂π)) := by
  obtain ⟨C, hC⟩ := mean_bound hs hg m
  exact SecondBound.tendsto hp (continuous_apply 0)
    (Eventually.of_forall fun n => hC h hh (cube n))

lemma plus_mean_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {u : ℝ → State} {π : State}
    (hu : ∀ h > 0, StateLimit (fun n => finiteLaw s g m h (cube n)) atTop (u h))
    (hp : StateLimit u (𝓝[>] 0) π) :
    Integrable (fun σ => σ 0) π ∧
      Tendsto (fun h => ∫ σ, σ 0 ∂u h) (𝓝[>] 0) (𝓝 (∫ σ, σ 0 ∂π)) := by
  obtain ⟨C, hC⟩ := mean_bound hs hg m
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), SecondBound (fun σ => σ 0) C (u h) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h hh
    exact SecondBound.of_limit (hu h hh.1) (continuous_apply 0)
      (Eventually.of_forall fun n => hC h ⟨hh.1.le, hh.2⟩ (cube n))
  have hc : Continuous (fun σ : Spin => σ 0) := continuous_apply _
  exact ⟨(SecondBound.of_limit hp hc hb).integrable hc, SecondBound.tendsto hp hc hb⟩

theorem plus_moment {s g m : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    {π : State} (hp : Plus s g m π) : Integrable (fun σ => σ 0) π := by
  obtain ⟨u, hu, hp⟩ := hp
  exact (plus_mean_limit hs hg hu hp).1

theorem plus_monotone {s g m m' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hm : m ≤ m')
    {π π' : State} (hp : Plus s g m π) (hp' : Plus s g m' π') :
    (∫ σ, σ 0 ∂π') ≤ ∫ σ, σ 0 ∂π := by
  obtain ⟨u, hu, hp⟩ := hp
  obtain ⟨v, hv, hp'⟩ := hp'
  refine le_of_tendsto_of_tendsto (plus_mean_limit hs hg hv hp').2
    (plus_mean_limit hs hg hu hp).2 ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h hh
  have hh' : h ∈ Icc (0:ℝ) 1 := ⟨hh.1.le, hh.2⟩
  refine le_of_tendsto_of_tendsto (field_mean_limit hs hg hh' (hv h hh.1))
    (field_mean_limit hs hg hh' (hu h hh.1)) (Eventually.of_forall fun n => ?_)
  simpa using mass_monotone hs hg hh.1.le hm (cube n) 1 (fun _ => 0)

end ConformalQFT.Lattice
