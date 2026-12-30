import ConformalQFT.GrowthComplete
import ConformalPhi4.FieldBorel

/-! A uniform bound for the two-sided Laplace integral near zero. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ConformalQFT
namespace Growth
open ConformalPhi4 SchwartzSep

lemma exp_le_add {x y z : ℝ} (h : x ≤ max y z) :
    Real.exp x ≤ Real.exp y + Real.exp z := by
  rcases le_max_iff.mp h with hy | hz
  · exact (Real.exp_le_exp.mpr hy).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr hz).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

variable {ν : Law} (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
include he

lemma exp_abs_integrable (f : Test) : Integrable (fun φ => Real.exp |φ f|) ν := by
  refine ((he f).add (he (-f))).mono' (FieldBorel.cont_ev f).abs.rexp.aestronglyMeasurable
    (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply exp_le_add
  rw [map_neg, ← abs_eq_max_neg]

private lemma closed_laplace (j : ℕ) :
    IsClosed {f : Test | ∫ φ, Real.exp |φ f| ∂ν ≤ j} := by
  let F (f : Test) (φ : Config) := ENNReal.ofReal (Real.exp |φ f|)
  have heq (f : Test) : ENNReal.ofReal (∫ φ, Real.exp |φ f| ∂ν) = ∫⁻ φ, F f φ ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (exp_abs_integrable he f)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  refine IsSeqClosed.isClosed fun u f hu huf => ?_
  change ∫ φ, Real.exp |φ f| ∂ν ≤ j
  rw [← ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg j), heq]
  have hlim (φ : Config) : liminf (fun i => F (u i) φ) atTop = F f φ := by
    have hφ : Tendsto (fun i => φ (u i)) atTop (𝓝 (φ f)) :=
      ((φ : Test →L[ℝ] ℝ).continuous.tendsto f).comp huf
    exact (ENNReal.tendsto_ofReal hφ.abs.rexp).liminf_eq
  have hm (i : ℕ) : Measurable (F (u i)) :=
    (FieldBorel.cont_ev (u i)).abs.rexp.measurable.ennreal_ofReal
  simp_rw [← hlim]
  refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (.of_forall fun i => ?_))
  rw [← heq]
  exact ENNReal.ofReal_le_ofReal (hu i)

/-- Fatou and Baire give a ball around some `g`. Evaluating at both `g+f` and `g-f`
then bounds the integral on a ball around zero, with one fixed Schwartz seminorm. -/
theorem laplace_bound :
    ∃ r : ℕ, ∃ a > (0 : ℝ), ∃ J > (0 : ℝ), ∀ f : Test, P R3 r f ≤ a →
      ∫ φ, Real.exp |φ f| ∂ν ≤ J := by
  have : BaireSpace Test := test_baire
  let S (j : ℕ) := {f : Test | ∫ φ, Real.exp |φ f| ∂ν ≤ j}
  have hS : ⋃ j, S j = univ := eq_univ_of_forall fun f =>
    mem_iUnion.mpr (exists_nat_ge (∫ φ, Real.exp |φ f| ∂ν))
  obtain ⟨j, g, hg⟩ := nonempty_interior_of_iUnion_of_closed (closed_laplace he) hS
  obtain ⟨s, b, hb, hs⟩ := ((schwartz_withSeminorms ℝ R3 ℝ).mem_nhds_iff g (S j)).mp
    (mem_interior_iff_mem_nhds.mp hg)
  let r := s.sup (fun q => max q.1 q.2)
  have hP : s.sup (schwartzSeminormFamily ℝ R3 ℝ) ≤ P R3 r := by
    refine Finset.sup_mono fun q hq => ?_
    have hq' : max q.1 q.2 ≤ r := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  refine ⟨r, b/2, half_pos hb, 2 * j + 1, by positivity, fun f hf => ?_⟩
  have hfg (u : Test) (hu : P R3 r u ≤ b/2) : ∫ φ, Real.exp |φ (g + u)| ∂ν ≤ j := by
    apply hs
    rw [Seminorm.mem_ball, add_sub_cancel_left]
    exact (hP u).trans_lt (hu.trans_lt (half_lt_self hb))
  have h1 := hfg f hf
  have h2 := hfg (-f) (by rwa [map_neg_eq_map])
  refine le_trans (integral_mono (exp_abs_integrable he f)
    ((exp_abs_integrable he (g+f)).add (exp_abs_integrable he (g + -f))) ?_) ?_
  · intro φ
    apply exp_le_add
    rw [map_add, map_add, map_neg]
    by_contra! h
    rw [max_lt_iff, abs_lt, abs_lt] at h
    rcases abs_cases (φ f) with h' | h' <;> linarith
  · simp only [Pi.add_apply]
    rw [integral_add (exp_abs_integrable he _) (exp_abs_integrable he _)]
    linarith

end Growth
end ConformalQFT
