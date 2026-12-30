import ConformalQFT.Definitions
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Completeness of the real Schwartz space, for the Baire argument in OS E0''. -/

open Filter Topology
open scoped SchwartzMap Uniformity

namespace ConformalQFT
namespace Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma cauchy_deriv {u : ℕ → 𝓢(E, ℝ)} (hu : CauchySeq u)
    (k n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x‖ < ε := by
  have ht := ((IsUniformAddGroup.cauchy_map_iff_tendsto atTop u).mp hu).2
  rw [prod_atTop_atTop_eq] at ht
  obtain ⟨⟨a, b⟩, hab⟩ := ((schwartz_withSeminorms ℝ E ℝ).tendsto_nhds_atTop _ _).mp ht
    (k, n) ε hε
  refine ⟨max a b, fun i hi j hj x => ?_⟩
  have h := hab (i, j) ⟨le_trans (le_max_left _ _) hi, le_trans (le_max_right _ _) hj⟩
  simp only [sub_zero, SchwartzMap.schwartzSeminormFamily_apply] at h
  have hsub : iteratedFDeriv ℝ n (u i - u j : 𝓢(E, ℝ)) x =
      iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x :=
    iteratedFDeriv_sub_apply ((u i).contDiffAt n) ((u j).contDiffAt n)
  rw [← hsub]
  exact (SchwartzMap.le_seminorm ℝ k n (u i - u j) x).trans_lt h

private lemma limit_smooth (u : ℕ → 𝓢(E, ℝ))
    (g : (n : ℕ) → E → E [×n]→L[ℝ] ℝ)
    (hg : ∀ n, TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i)) (g n) atTop) :
    ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ n, iteratedFDeriv ℝ n f = g n := by
  let f := (continuousMultilinearCurryFin0 ℝ E ℝ) ∘ g 0
  have hd (n : ℕ) (x : E) : HasFDerivAt (g n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ (g (n+1) x)) x := by
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ
    refine hasFDerivAt_of_tendstoUniformly
      (e.isometry.uniformContinuous.comp_tendstoUniformly (hg (n+1))) ?_ ((hg n).tendsto_at) x
    intro i y
    exact ((u i).smooth (n+1)).differentiable_iteratedFDeriv
      (m := n) (by exact_mod_cast Nat.lt_succ_self n) y |>.hasFDerivAt
  have he (n : ℕ) : iteratedFDeriv ℝ n f = g n := by
    induction n with
    | zero => ext x : 1; simp [iteratedFDeriv_zero_eq_comp, f]
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      rw [Function.comp_apply, (hd n x).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨f, contDiff_iff_continuous_differentiable.mpr ?_, he⟩
  have h (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n f) := by
    rw [he]; exact fun x => (hd n x).differentiableAt
  exact ⟨fun n _ => (h n).continuous, fun n _ => h n⟩

/-- Uniform convergence of all derivatives gives a smooth limit. Passing to the limit
in the weighted Cauchy bounds gives rapid decay and convergence in each seminorm. -/
theorem schwartz_complete : CompleteSpace 𝓢(E, ℝ) := by
  have : (𝓤 𝓢(E, ℝ)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc (n : ℕ) (x : E) : CauchySeq fun i => iteratedFDeriv ℝ n (u i) x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := cauchy_deriv hu 0 n ε hε
    exact ⟨N, fun i hi j hj => by simpa [dist_eq_norm] using hN i hi j hj x⟩
  choose g hg using fun n x => cauchySeq_tendsto_of_complete (hc n x)
  have hw (k n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ∀ x : E, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - g n x‖ ≤ ε := by
    obtain ⟨N, hN⟩ := cauchy_deriv hu k n ε hε
    filter_upwards [eventually_ge_atTop N] with i hi x
    refine le_of_tendsto (((tendsto_const_nhds.sub (hg n x)).norm).const_mul _) ?_
    exact (eventually_ge_atTop N).mono fun j hj => (hN i hi j hj x).le
  have hU (n : ℕ) : TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i)) (g n) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hw 0 n (ε/2) (half_pos hε)] with i hi x
    rw [dist_comm, dist_eq_norm]
    simpa using (hi x).trans_lt (half_lt_self hε)
  obtain ⟨f, hf, he⟩ := limit_smooth u g hU
  have hdec (k n : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
    obtain ⟨i, hi⟩ := (hw k n 1 one_pos).exists
    refine ⟨SchwartzMap.seminorm ℝ k n (u i) + 1, fun x => ?_⟩
    rw [he]
    have h := norm_sub_le (iteratedFDeriv ℝ n (u i) x) (iteratedFDeriv ℝ n (u i) x - g n x)
    rw [sub_sub_cancel] at h
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg x) k)).trans ?_
    rw [mul_add]
    exact add_le_add (SchwartzMap.le_seminorm ℝ k n (u i) x) (hi x)
  let F : 𝓢(E, ℝ) := ⟨f, hf, hdec⟩
  refine ⟨F, ((schwartz_withSeminorms ℝ E ℝ).tendsto_nhds _ _).mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  filter_upwards [hw k n (ε/2) (half_pos hε)] with i hi
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (u i - F) (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  have hsub : iteratedFDeriv ℝ n (u i - F : 𝓢(E, ℝ)) x =
      iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n f x :=
    iteratedFDeriv_sub_apply ((u i).contDiffAt n) (F.contDiffAt n)
  rw [hsub, he]
  exact hi x

theorem test_baire : BaireSpace Test := by
  have : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : CompleteSpace Test := schwartz_complete
  infer_instance

end Growth
end ConformalQFT
