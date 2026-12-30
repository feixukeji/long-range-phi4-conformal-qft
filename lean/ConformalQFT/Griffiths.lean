import ConformalQFT.GriffithsReplica

/-! Correlation inequalities for the normalized finite-volume lattice law. -/

namespace ConformalQFT.Lattice

open MeasureTheory

namespace Griffiths

noncomputable section

variable {s g m m' h : ℝ} {n : ℕ}

def partition (s g m h : ℝ) (E : Finset Site) := ∫ t : Space E, W s g m h t

def moment (s g m h : ℝ) (E : Finset Site) (x : Fin n → Site) :=
  ∫ t : Space E, W s g m h t * obs E x t

lemma partition_pos (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site) :
    0 < partition s g m h E :=
  integral_exp_pos (f := logW s g m h (E := E)) (weight_integrable hs hg m h E)

lemma free_density (s g m h : ℝ) (E : Finset Site) :
    specification s g m h E 0 = (volume : Measure (Space E)).tilted (logW s g m h) := by
  simp only [specification, logW_eq]

lemma law_probability (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site) :
    IsProbabilityMeasure (finiteLaw s g m h E) := by
  rw [finiteLaw, free_density]
  have : IsProbabilityMeasure ((volume : Measure (Space E)).tilted (logW s g m h)) :=
    isProbabilityMeasure_tilted (weight_integrable hs hg m h E)
  exact Measure.isProbabilityMeasure_map (replace_measurable E).aemeasurable

lemma monomial_measurable (x : Fin n → Site) : Measurable (fun σ : Spin => ∏ i, σ (x i)) :=
  Finset.measurable_prod _ fun i _ => measurable_pi_apply (x i)

lemma law_integrable (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site)
    (x : Fin n → Site) : Integrable (fun σ => ∏ i, σ (x i)) (finiteLaw s g m h E) := by
  rw [finiteLaw, free_density,
    integrable_map_measure (monomial_measurable x).aestronglyMeasurable
      (replace_measurable E).aemeasurable,
    integrable_tilted_iff (f := logW s g m h) (weight_integrable hs hg m h E)]
  exact moment_integrable hs hg m h E x

lemma law_moment (s g m h : ℝ) (E : Finset Site) (x : Fin n → Site) :
    (∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h E) = moment s g m h E x / partition s g m h E := by
  rw [finiteLaw, integral_map (replace_measurable E).aemeasurable
    (monomial_measurable x).aestronglyMeasurable, free_density, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div, moment, partition, W, obs]

/-- Integrate the two-copy sign inequality and separate the products by Fubini. -/
lemma compare_moments (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h) (hm : m ≤ m')
    (E : Finset Site) (x : Fin n → Site) :
    moment s g m' h E x * partition s g m h E ≤ moment s g m h E x * partition s g m' h E := by
  let F (t : Space E) := W s g m h t
  let H (t : Space E) := W s g m' h t
  let U (t : Space E) := F t * obs E x t
  let V (t : Space E) := H t * obs E x t
  have hF : Integrable F := weight_integrable hs hg m h E
  have hH : Integrable H := weight_integrable hs hg m' h E
  have hU : Integrable U := moment_integrable hs hg m h E x
  have hV : Integrable V := moment_integrable hs hg m' h E x
  have he (t : PairSpace E) : difference s g m m' h x t =
      U t.1 * H t.2 - F t.1 * V t.2 := by
    unfold difference U V F H
    ring
  have hi : Integrable (difference s g m m' h x (E := E)) (volume.prod volume) := by
    rw [funext he]
    exact (hU.mul_prod hH).sub (hF.mul_prod hV)
  have hhaar : Measure.IsAddHaarMeasure (volume.prod volume : Measure (PairSpace E)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Space E)) (volume : Measure (Space E))
  have hp := integral_of_signs mix mix_twice hi (good_difference hs g hm hh x)
  simp_rw [he] at hp
  rw [integral_sub (hU.mul_prod hH) (hF.mul_prod hV), integral_prod_mul, integral_prod_mul,
    sub_nonneg, mul_comm (∫ t, F t)] at hp
  exact hp

end
end Griffiths

open Griffiths

theorem finite_correlation {s g m h : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (E : Finset Site) :
    let P := finiteLaw s g m h E
    IsProbabilityMeasure P ∧ ∀ (n : ℕ) (x : Fin n → Site),
      Integrable (fun σ => ∏ i, σ (x i)) P ∧ 0 ≤ ∫ σ, ∏ i, σ (x i) ∂P := by
  refine ⟨law_probability hs hg m h E, fun n x => ⟨law_integrable hs hg m h E x, ?_⟩⟩
  rw [law_moment]
  exact div_nonneg (moment_nonneg hs hg m hh E x) (partition_pos hs hg m h E).le

theorem mass_monotone {s g m m' h : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g)
    (hh : 0 ≤ h) (hm : m ≤ m') (E : Finset Site) (n : ℕ) (x : Fin n → Site) :
    (∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m' h E) ≤ ∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h E := by
  rw [law_moment, law_moment,
    div_le_div_iff₀ (partition_pos hs hg m' h E) (partition_pos hs hg m h E)]
  exact compare_moments hs hg hh hm E x

end ConformalQFT.Lattice
