import ConformalQFT.SpinCompactMoment
import ConformalPhi4.Determined

/-! Determinacy on the countable spin product via finite-dimensional projections. -/

open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice
namespace SpinCompact
noncomputable section

variable {P : State} [IsProbabilityMeasure P] {I : Finset Site}

def linear (a : I → ℝ) (σ : Spin) := ∑ i : I, a i * σ i.val

private lemma linear_meas (a : I → ℝ) : Measurable (linear a) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i.val)

/-- A finite linear combination has an absolute exponential moment by comparison
with the largest coordinate. Include the empty projection. -/
private lemma linear_exp (a : I → ℝ)
    (he : ∀ b : ℝ, ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) P) :
    Integrable (fun σ => Real.exp |linear a σ|) P := by
  let B := ∑ i, |a i|
  have hi : Integrable (fun σ => ∑ i : I, Real.exp (B * |σ i.val|)) P :=
    integrable_finsetSum _ fun i _ => he B i.val
  refine ((integrable_const (1:ℝ)).add hi).mono' (linear_meas a).abs.exp.aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change _ ≤ 1 + ∑ i : I, Real.exp (B * |σ i.val|)
  cases isEmpty_or_nonempty I with
  | inl h => simp [linear]
  | inr h =>
    obtain ⟨i,hi,hmax⟩ := Finset.univ.exists_max_image (fun i : I => |σ i.val|) Finset.univ_nonempty
    have hb : |linear a σ| ≤ B * |σ i.val| := by
      unfold B linear
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax j hj) (abs_nonneg _)
    exact (Real.exp_le_exp.mpr hb).trans
      ((Finset.single_le_sum (f := fun j : I => Real.exp (B * |σ j.val|))
        (fun _ _ => (Real.exp_pos _).le) hi).trans (le_add_of_nonneg_left zero_le_one))

private lemma linear_moment (a : I → ℝ) (n : ℕ)
    (he : ∀ x : Site, Integrable (fun σ => Real.exp (1 * |σ x|)) P) :
    ∫ σ, linear a σ ^ n ∂P = ∑ u : Fin n → I, (∏ j, a (u j)) *
      ∫ σ, ∏ j, σ (u j).val ∂P := by
  let G (u : Fin n → I) (σ : Spin) := (∏ j, a (u j)) * ∏ j, σ (u j).val
  have hi (u) : Integrable (G u) P :=
    (monomial_integrable he (fun j => (u j).val)).const_mul _
  have heq (σ) : linear a σ ^ n = ∑ u, G u σ := by
    rw [linear, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun u _ => Finset.prod_mul_distrib
  simp_rw [heq]
  rw [integral_finsetSum _ (fun u _ => hi u)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

private lemma linear_char_eq {P' : State} [IsProbabilityMeasure P'] (a : I → ℝ)
    (he : ∀ b : ℝ, ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) P)
    (he' : ∀ b : ℝ, ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) P')
    (hm : ∀ n : ℕ, ∀ x : Fin n → Site, (∫ σ, ∏ j, σ (x j) ∂P) = ∫ σ, ∏ j, σ (x j) ∂P') :
    (∫ σ, Complex.exp (linear a σ * Complex.I) ∂P') =
      ∫ σ, Complex.exp (linear a σ * Complex.I) ∂P := by
  have h1 : Integrable (fun σ => Real.exp (linear a σ)) P :=
    (linear_exp a he).mono' (linear_meas a).exp.aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_abs_self _))
  have h2 : Integrable (fun σ => Real.exp (-linear a σ)) P :=
    (linear_exp a he).mono' (linear_meas a).neg.exp.aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_abs _))
  have hi (Q : State) [IsProbabilityMeasure Q]
      (hq : ∀ b : ℝ, ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) Q) (n : ℕ) :
      Integrable (fun σ => linear a σ ^ n) Q := by
    refine ((linear_exp a hq).const_mul (n.factorial : ℝ)).mono'
      ((linear_meas a).pow_const _).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    exact (div_le_iff₀' hf).mp
      (Real.pow_div_factorial_le_exp |linear a σ| (abs_nonneg _) n)
  refine ConformalPhi4.Determined.char_eq (linear_meas a) (linear_meas a) h1 h2
    (hi P' he') (hi P he) fun n => ?_
  rw [linear_moment a n (he' 1), linear_moment a n (he 1)]
  exact Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (hm n fun j => (u j).val).symm

end
end SpinCompact

/-- Equality of all mixed moments determines a lattice state under single-site
exponential integrability. No independence of the coordinates is required. -/
theorem state_moments_ext {π π' : State} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (he : ∀ μ ∈ ({π,π'} : Set State), ∀ b : ℝ, ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) μ)
    (hm : ∀ n : ℕ, ∀ x : Fin n → Site, (∫ σ, ∏ j, σ (x j) ∂π) = ∫ σ, ∏ j, σ (x j) ∂π') :
    π = π' := by
  classical
  refine IsProjectiveLimit.unique (P := fun I => π.map I.restrict) (fun I => rfl) fun I => ?_
  change π'.map I.restrict = π.map I.restrict
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let a (i : I) := L (Pi.single i 1)
  have hL (σ : Spin) : L (I.restrict σ) = SpinCompact.linear a σ := by
    have h : I.restrict σ = ∑ i : I, σ i.val • (Pi.single i 1 : I → ℝ) := by
      funext i
      simp [Finset.restrict, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hr : Measurable (fun σ : Spin => I.restrict σ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  rw [charFunDual_apply, charFunDual_apply, integral_map hr.aemeasurable (by fun_prop),
    integral_map hr.aemeasurable (by fun_prop)]
  simp only [hL]
  exact SpinCompact.linear_char_eq a (he π (by simp)) (he π' (by simp)) hm

end ConformalQFT.Lattice
