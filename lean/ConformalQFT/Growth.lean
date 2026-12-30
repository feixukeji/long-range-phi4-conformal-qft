import ConformalQFT.GrowthLaplace

/-! The Osterwalder–Schrader growth condition E0'' on complex product tests. -/

open MeasureTheory

namespace ConformalQFT
open ConformalPhi4 SchwartzSep

namespace Growth

private lemma rescale (r : ℕ) {a : ℝ} (ha : 0 < a) (f : Test) :
    ∃ g : Test, P R3 r g ≤ a ∧ ∀ φ : Config, |φ f| = a⁻¹ * P R3 r f * |φ g| := by
  rcases (apply_nonneg (P R3 r) f).eq_or_lt with hz | hp
  · have hf : f = 0 := by
      apply SchwartzMap.ext
      intro x
      have h := le_P (Nat.zero_le r) (Nat.zero_le r) f x
      rw [← hz, pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact norm_le_zero_iff.mp h
    subst f
    exact ⟨0, by simpa using ha.le, fun φ => by simp⟩
  refine ⟨(a / P R3 r f) • f, ?_, fun φ => ?_⟩
  · rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos ha hp)]
    field_simp

/-- Use a largest factor to reduce a product to a sum of exponentials. The constant
term covers the empty product. -/
private lemma prod_le {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, Real.exp (x i) ≤ y i) :
    ∏ i, x i ≤ (n.factorial : ℝ) * (1 + ∑ i, y i) := by
  by_cases hn : n = 0
  · subst n; simp
  obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_max_image x
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have hpow := Real.pow_div_factorial_le_exp (x i) (hx i) n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hfac, mul_comm] at hpow
  calc
    ∏ j, x j ≤ ∏ _j : Fin n, x i := Finset.prod_le_prod (fun j _ => hx j) hmax
    _ = x i ^ n := by simp
    _ ≤ (n.factorial : ℝ) * Real.exp (x i) := hpow
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hfac.le
      exact (hy i).trans ((Finset.single_le_sum (f := y)
        (fun j _ => (Real.exp_pos _).le.trans (hy j)) hi).trans (le_add_of_nonneg_left zero_le_one))

private lemma factor_le (n : ℕ) {B J : ℝ} (hB : 0 < B) (hJ : 0 < J) :
    B ^ n * (n.factorial : ℝ) * (1 + n * (J + J)) ≤
      (1 + (J + J)) * Real.exp (2 * B) * (n.factorial : ℝ)^2 := by
  have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpow := Real.pow_div_factorial_le_exp (2 * B) (by positivity) n
  rw [div_le_iff₀ hfac] at hpow
  calc
    _ ≤ B ^ n * (n.factorial : ℝ) * (2 ^ n + 2 ^ n * (J + J)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add h1 (mul_le_mul_of_nonneg_right hn (by positivity))) (by positivity)
    _ = (1 + (J + J)) * (2 * B) ^ n * (n.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ (1 + (J + J)) * (Real.exp (2 * B) * n.factorial) * n.factorial := by gcongr
    _ = _ := by ring

private lemma continuous_eval (f : Test × Test) :
    Continuous (fun φ : Config => complexEval φ f) :=
  (Complex.continuous_ofReal.comp (FieldBorel.cont_ev f.1)).add
    ((Complex.continuous_ofReal.comp (FieldBorel.cont_ev f.2)).mul continuous_const)

private lemma product_bound {n : ℕ} (f : Fin n → Test × Test) (r : ℕ) {B : ℝ} (hB : 0 < B)
    (g h : Fin n → Test) (φ : Config)
    (hg : ∀ i, |φ (f i).1| = B * P R3 r (f i).1 * |φ (g i)|)
    (hh : ∀ i, |φ (f i).2| = B * P R3 r (f i).2 * |φ (h i)|) :
    ‖∏ i, complexEval φ (f i)‖ ≤
      (B ^ n * (n.factorial : ℝ) * ∏ i, (P R3 r (f i).1 + P R3 r (f i).2)) *
        (1 + ∑ i, (Real.exp |φ (g i)| + Real.exp |φ (h i)|)) := by
  let x (i : Fin n) := max |φ (g i)| |φ (h i)|
  let q (i : Fin n) := P R3 r (f i).1 + P R3 r (f i).2
  have hq (i : Fin n) : 0 ≤ q i := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hx (i : Fin n) : 0 ≤ x i := (abs_nonneg _).trans (le_max_left _ _)
  have hi (i : Fin n) : ‖complexEval φ (f i)‖ ≤ B * q i * x i := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hg, hh]
    unfold q
    rw [mul_add, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hB.le (apply_nonneg _ _)))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hB.le (apply_nonneg _ _)))
  have hp := prod_le x (fun i => Real.exp |φ (g i)| + Real.exp |φ (h i)|)
    hx (fun _ => exp_le_add le_rfl)
  rw [norm_prod]
  calc
    _ ≤ ∏ i, B * q i * x i := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hi i)
    _ = (B^n * ∏ i, q i) * ∏ i, x i := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      have hq' := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hq i)
      refine (mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hB.le _) hq')).trans_eq ?_
      unfold q
      ring

end Growth

open Growth

/-- OS E0'' follows from finite Laplace integrals in every real test direction. -/
theorem growth (ν : Law) [IsProbabilityMeasure ν]
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) : Growth ν := by
  obtain ⟨r, a, ha, J, hJ, hbd⟩ := laplace_bound he
  refine ⟨r, (1 + (J + J)) * Real.exp (2 * a⁻¹), by positivity, fun n f => ?_⟩
  choose g hg hge using fun i => rescale r ha (f i).1
  choose h hh hhe using fun i => rescale r ha (f i).2
  let D (i : Fin n) (φ : Config) := Real.exp |φ (g i)| + Real.exp |φ (h i)|
  have hi (i : Fin n) : Integrable (D i) ν :=
    (exp_abs_integrable he (g i)).add (exp_abs_integrable he (h i))
  have hd (i : Fin n) : ∫ φ, D i φ ∂ν ≤ J + J := by
    unfold D
    rw [integral_add (exp_abs_integrable he _) (exp_abs_integrable he _)]
    exact add_le_add (hbd _ (hg i)) (hbd _ (hh i))
  have hs : Integrable (fun φ => ∑ i, D i φ) ν := integrable_finsetSum _ fun i _ => hi i
  let Q := ∏ i, (P R3 r (f i).1 + P R3 r (f i).2)
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let K := (a⁻¹)^n * (n.factorial : ℝ) * Q
  have hK : 0 ≤ K := by unfold K; positivity
  have hdom : Integrable (fun φ => K * (1 + ∑ i, D i φ)) ν :=
    ((integrable_const _).add hs).const_mul K
  have hle : ∀ φ, ‖∏ i, complexEval φ (f i)‖ ≤ K * (1 + ∑ i, D i φ) :=
    fun φ => product_bound f r (inv_pos.mpr ha) g h φ (fun i => hge i φ) (fun i => hhe i φ)
  have hc : Continuous fun φ => ∏ i, complexEval φ (f i) :=
    continuous_finsetProd _ fun i _ => continuous_eval (f i)
  refine ⟨hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hle),
    (norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hle)).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) hs,
    integral_finsetSum _ (fun i _ => hi i), integral_const, probReal_univ, one_smul]
  have hsum : ∑ i, ∫ φ, D i φ ∂ν ≤ n * (J + J) := by
    simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hsum 1) hK).trans ?_
  unfold K
  rw [mul_right_comm _ Q]
  exact mul_le_mul_of_nonneg_right (factor_le n (inv_pos.mpr ha) hJ) hQ

end ConformalQFT
