/-
引理 14.1(b) 的正定性：`u = g * g`、`w = ρ * ρ`（`g`、`ρ` 偶、连续、紧支）时，`Γ_k` 是正定函数；
并且 `Γ_k(x - y)` 是 `∫ τ^{p-1} ∫ h_τ(τx - z) h_τ(τy - z) dz dτ` 的形式。
-/
import ConformalPhi4.Cov141

open MeasureTheory Filter Topology Set Function

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Cov141

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- 自卷积。 -/
noncomputable def cv (μ : Measure E) (g : E → ℝ) (x : E) : ℝ := ∫ z, g z * g (x - z) ∂μ

variable {g ρ : E → ℝ}

lemma cv_pos (hg : ∀ x, g (-x) = g x) (A B : E) :
    cv μ g (A - B) = ∫ z, g (A - z) * g (B - z) ∂μ := by
  rw [cv, ← integral_sub_left_eq_self (fun z => g z * g (A - B - z)) μ A]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [show A - B - (A - z) = -(B - z) by abel, hg]

lemma cs_int {F : E → ℝ} (hF : Continuous F) {R : ℝ} (h : ∀ x, R < ‖x‖ → F x = 0) : Integrable F μ := by
  refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact h x hx

/-- `∑ c_i c_j (g*g)(A_i - A_j) = ∫ (∑ c_i g(A_i - z))² dz ≥ 0`。 -/
lemma cv_nonneg (hgc : Continuous g) (hg : ∀ x, g (-x) = g x) {R : ℝ} (hs : ∀ x, R < ‖x‖ → g x = 0)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (A : ι → E) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * cv μ g (A i - A j) := by
  have hi : ∀ i j, Integrable (fun z => c i * c j * (g (A i - z) * g (A j - z))) μ := fun i j => by
    refine Integrable.const_mul (cs_int (R := R + ‖A i‖) (by fun_prop) fun z hz => ?_) _
    rw [hs (A i - z), zero_mul]
    have := norm_sub_norm_le z (A i)
    rw [norm_sub_rev] at this; linarith
  have e : ∑ i ∈ S, ∑ j ∈ S, c i * c j * cv μ g (A i - A j) = ∫ z, (∑ i ∈ S, c i * g (A i - z)) ^ 2 ∂μ := by
    have h1 : ∀ z, (∑ i ∈ S, c i * g (A i - z)) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, c i * c j * (g (A i - z) * g (A j - z)) := fun z => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, cv_pos hg]
  rw [e]; exact integral_nonneg fun _ => sq_nonneg _

lemma hcs2 {F : E → E → ℝ} (r : ℝ) (h : ∀ a b, r < ‖a‖ ∨ r < ‖b‖ → F a b = 0) : HasCompactSupport (uncurry F) := by
  have cb := isCompact_closedBall (0 : E)
  refine HasCompactSupport.intro ((cb r).prod (cb r)) fun q hq => h q.1 q.2 ?_
  rw [mem_prod, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right, not_and_or,
    not_le, not_le] at hq
  exact hq

lemma sm_cont' {f : E → ℝ} (hρc : Continuous ρ) {R : ℝ} (hρs : ∀ x, R < ‖x‖ → ρ x = 0) (hf : Continuous f) (s : ℝ) :
    Continuous (sm μ ρ s f) := by
  have h1 : sm μ ρ s f = fun x => ∫ y in Metric.closedBall (0 : E) R, ρ y * f (x - s • y) ∂μ := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hρs y hy, zero_mul]
  rw [h1]
  exact continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _)

lemma cv_eq_sm : cv μ g = sm μ g 1 g := by funext x; simp only [cv, sm, one_smul]

lemma cv_cont (hgc : Continuous g) {R : ℝ} (hgs : ∀ x, R < ‖x‖ → g x = 0) : Continuous (cv μ g) := by
  rw [cv_eq_sm]; exact sm_cont' (μ := μ) hgc hgs hgc 1

lemma sm_supp {f : E → ℝ} {R : ℝ} (hρs : ∀ x, R < ‖x‖ → ρ x = 0) (hfs : ∀ x, R < ‖x‖ → f x = 0)
    (σ : ℝ) {x : E} (hx : R + |σ| * R < ‖x‖) : sm μ ρ σ f x = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : R < ‖y‖
  · simp only [hρs y hy, zero_mul, Pi.zero_apply]
  · have h1 := norm_sub_norm_le x (σ • y)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hy) (abs_nonneg σ)
    simp only [hfs (x - σ • y) (by linarith), mul_zero, Pi.zero_apply]

/-- `(g*g) * (ρ*ρ)_σ = (g*ρ_σ) * (g*ρ_σ)`。 -/
lemma cv_sm (hgc : Continuous g) (hρc : Continuous ρ) {R : ℝ} (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (hρs : ∀ x, R < ‖x‖ → ρ x = 0) (σ : ℝ) (X : E) :
    sm μ (cv μ ρ) σ (cv μ g) X = cv μ (sm μ ρ σ g) X := by
  have hR : 0 ≤ |R| := abs_nonneg R
  have hgs' : ∀ x, |R| < ‖x‖ → g x = 0 := fun x hx => hgs x ((le_abs_self R).trans_lt hx)
  have hρs' : ∀ x, |R| < ‖x‖ → ρ x = 0 := fun x hx => hρs x ((le_abs_self R).trans_lt hx)
  -- 左边 = ∫ρ(a)∫ρ(b)∫ g(z) g(X - σa - σb - z)
  have h1 : sm μ (cv μ ρ) σ (cv μ g) X = ∫ a, ρ a * ∫ b, ρ b * cv μ g (X - σ • a - σ • b) ∂μ ∂μ := by
    have hcv : Continuous (cv μ g) := cv_cont hgc hgs
    calc sm μ (cv μ ρ) σ (cv μ g) X = ∫ y, ∫ a, ρ a * ρ (y - a) * cv μ g (X - σ • y) ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          beta_reduce
          rw [integral_mul_const]; rfl
      _ = ∫ a, ∫ y, ρ a * ρ (y - a) * cv μ g (X - σ • y) ∂μ ∂μ := by
          refine integral_integral_swap_of_hasCompactSupport (by fun_prop) (hcs2 (2 * |R|) fun y a h => ?_)
          by_cases ha : R < ‖a‖
          · rw [hρs a ha]; ring
          · rw [hρs (y - a) ?_]; · ring
            have h3 := norm_sub_norm_le y a
            have h4 := le_abs_self R
            rcases h with h | h <;> linarith [abs_nonneg R]
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun a => ?_)
          beta_reduce
          rw [← integral_const_mul, ← integral_add_right_eq_self _ a]
          refine integral_congr_ae (Eventually.of_forall fun b => ?_)
          beta_reduce
          rw [add_sub_cancel_right, smul_add, show X - (σ • b + σ • a) = X - σ • a - σ • b by abel]; ring
  -- `∫ (f * ρ_σ)(z) g(Y - z) dz = ∫ ρ(b) ∫ f(z) g(Y - σ b - z) dz db`
  have key : ∀ {f : E → ℝ} (_ : Continuous f) (r : ℝ) (_ : ∀ x, r < ‖x‖ → f x = 0) (Y : E),
      ∫ z, sm μ ρ σ g z * f (Y - z) ∂μ = ∫ b, ρ b * ∫ z, g z * f (Y - σ • b - z) ∂μ ∂μ := by
    intro f hf r hr Y
    calc ∫ z, sm μ ρ σ g z * f (Y - z) ∂μ = ∫ z, ∫ b, ρ b * g (z - σ • b) * f (Y - z) ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          beta_reduce
          rw [integral_mul_const]; rfl
      _ = ∫ b, ∫ z, ρ b * g (z - σ • b) * f (Y - z) ∂μ ∂μ := by
          refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
            (hcs2 (|R| + ‖Y‖ + |r|) fun z b h => ?_)
          by_cases hb : |R| < ‖b‖
          · rw [hρs' b hb]; ring
          · rw [hr (Y - z) ?_]; · ring
            have h3 := norm_sub_norm_le z Y
            rw [norm_sub_rev] at h3
            have h4 := le_abs_self r
            rcases h with h | h <;> linarith [abs_nonneg r, norm_nonneg Y]
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun b => ?_)
          beta_reduce
          rw [← integral_const_mul, ← integral_add_right_eq_self _ (σ • b)]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          beta_reduce
          rw [add_sub_cancel_right, show Y - (z + σ • b) = Y - σ • b - z by abel]; ring
  have hhc := sm_cont' (μ := μ) hρc hρs hgc σ
  have hhs : ∀ x, |R| + |σ| * |R| < ‖x‖ → sm μ ρ σ g x = 0 := fun x hx => sm_supp hρs' hgs' σ hx
  have hcomm : ∀ (a b : E → ℝ) (Y : E), ∫ z, a z * b (Y - z) ∂μ = ∫ z, b z * a (Y - z) ∂μ := fun a b Y => by
    rw [← integral_sub_left_eq_self (fun z => a z * b (Y - z)) μ Y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [sub_sub_cancel]; ring
  rw [h1, cv, key hhc _ hhs]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [hcomm g, key hgc _ hgs]; rfl

section main

variable {p L s R : ℝ}

/-- `Γ_k(x) = ∫_{1/L}^1 τ^{p-1} (h_τ * h_τ)(τ x) dτ`，`h_τ = g * ρ_{τ s}`。 -/
theorem Gk_eq (hp : 1 ≤ p) (hgc : Continuous g) (hρc : Continuous ρ) (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (hρs : ∀ x, R < ‖x‖ → ρ x = 0) (L s : ℝ) (x : E) :
    Gk μ p (cv μ g) (cv μ ρ) L s x =
      ∫ τ in (1 / L)..1, τ ^ (p - 1) * cv μ (sm μ ρ (τ * s) g) (τ • x) := by
  have hR : 0 ≤ |R| := abs_nonneg R
  have hρs' : ∀ x, |R| < ‖x‖ → ρ x = 0 := fun x hx => hρs x ((le_abs_self R).trans_lt hx)
  have cρ := cv_cont (μ := μ) hρc hρs
  have cg := cv_cont (μ := μ) hgc hgs
  have sρ : ∀ y, |R| + |R| < ‖y‖ → cv μ ρ y = 0 := fun y hy => by
    rw [cv_eq_sm]; exact sm_supp (μ := μ) (x := y) hρs' hρs' 1 (by simpa using hy)
  have h1 : ∀ y, cv μ ρ y * PU p (cv μ g) (1 / L) 1 (x - s • y) =
      ∫ τ in (1 / L)..1, cv μ ρ y * (τ ^ (p - 1) * cv μ g (τ • (x - s • y))) := fun y => by
    rw [intervalIntegral.integral_const_mul]; rfl
  have hj : Continuous (uncurry fun (y : E) (τ : ℝ) => cv μ ρ y * (τ ^ (p - 1) * cv μ g (τ • (x - s • y)))) := by
    have h2 : Continuous fun τ : ℝ => τ ^ (p - 1) := Real.continuous_rpow_const (by linarith)
    exact (cρ.comp continuous_fst).mul ((h2.comp continuous_snd).mul (cg.comp (by fun_prop)))
  have h3 : ∫ y, (∫ τ in (1 / L)..1, cv μ ρ y * (τ ^ (p - 1) * cv μ g (τ • (x - s • y)))) ∂μ =
      ∫ τ in (1 / L)..1, (∫ y, cv μ ρ y * (τ ^ (p - 1) * cv μ g (τ • (x - s • y))) ∂μ) := by
    refine (intervalIntegral_integral_swap ?_).symm
    have h4 : IntegrableOn (uncurry fun (τ : ℝ) (y : E) => cv μ ρ y * (τ ^ (p - 1) * cv μ g (τ • (x - s • y))))
        (uIcc (1 / L) 1 ×ˢ Metric.closedBall 0 (|R| + |R|)) (volume.prod μ) :=
      (hj.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall _ _))
    have h5 : IntegrableOn (uncurry fun (τ : ℝ) (y : E) => cv μ ρ y * (τ ^ (p - 1) * cv μ g (τ • (x - s • y))))
        (uIoc (1 / L) 1 ×ˢ univ) (volume.prod μ) := by
      refine h4.of_forall_sdiff_eq_zero (measurableSet_uIoc.prod MeasurableSet.univ) fun q hq => ?_
      have h6 : |R| + |R| < ‖q.2‖ := by
        by_contra h7
        exact hq.2 ⟨uIoc_subset_uIcc hq.1.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 h7⟩
      change cv μ ρ q.2 * _ = 0
      rw [sρ _ h6, zero_mul]
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h5
    exact h5
  change ∫ y, cv μ ρ y * PU p (cv μ g) (1 / L) 1 (x - s • y) ∂μ = _
  simp only [h1]
  rw [h3]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  beta_reduce
  rw [← cv_sm hgc hρc hgs hρs, sm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [smul_sub, smul_smul]; ring

/-- **引理 14.1(b)**，正定性。 -/
theorem lemma_14_1_b_pos (hp : 1 ≤ p) (hgc : Continuous g) (hρc : Continuous ρ) (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (hρs : ∀ x, R < ‖x‖ → ρ x = 0) (hg : ∀ x, g (-x) = g x) (hρ : ∀ x, ρ (-x) = ρ x) (hL : 1 ≤ L) (s : ℝ)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (x : ι → E) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * Gk μ p (cv μ g) (cv μ ρ) L s (x i - x j) := by
  have hL0 : 0 < L := by linarith
  have hR : 0 ≤ |R| := abs_nonneg R
  have hgs' : ∀ x, |R| < ‖x‖ → g x = 0 := fun x hx => hgs x ((le_abs_self R).trans_lt hx)
  have hρs' : ∀ x, |R| < ‖x‖ → ρ x = 0 := fun x hx => hρs x ((le_abs_self R).trans_lt hx)
  have cρ := cv_cont (μ := μ) hρc hρs
  have cg := cv_cont (μ := μ) hgc hgs
  have sρ : ∀ y, |R| + |R| < ‖y‖ → cv μ ρ y = 0 := fun y hy => by
    rw [cv_eq_sm]; exact sm_supp (μ := μ) (x := y) hρs' hρs' 1 (by simpa using hy)
  have h2 : Continuous fun τ : ℝ => τ ^ (p - 1) := Real.continuous_rpow_const (by linarith)
  set H : ℝ → E → ℝ := fun τ X => τ ^ (p - 1) * cv μ (sm μ ρ (τ * s) g) (τ • X) with hH
  have hHc : ∀ X, Continuous fun τ => H τ X := fun X => by
    have e : (fun τ => H τ X) = fun τ => τ ^ (p - 1) *
        ∫ y in Metric.closedBall (0 : E) (|R| + |R|), cv μ ρ y * cv μ g (τ • X - (τ * s) • y) ∂μ := by
      funext τ
      simp only [hH]
      rw [← cv_sm hgc hρc hgs hρs, sm]
      congr 1
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [sρ y hy, zero_mul]
    rw [e]
    exact h2.mul (continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _))
  have e : ∑ i ∈ S, ∑ j ∈ S, c i * c j * Gk μ p (cv μ g) (cv μ ρ) L s (x i - x j) =
      ∫ τ in (1 / L)..1, ∑ i ∈ S, ∑ j ∈ S, c i * c j * H τ (x i - x j) := by
    have i1 : ∀ i j, IntervalIntegrable (fun τ => c i * c j * H τ (x i - x j)) volume (1 / L) 1 := fun i j =>
      ((hHc _).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum fun i _ => by
      exact (continuous_finsetSum _ fun j _ => (hHc _).const_mul _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => i1 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, Gk_eq hp hgc hρc hgs hρs]
  rw [e]
  refine intervalIntegral.integral_nonneg ((div_le_one hL0).2 hL) fun τ hτ => ?_
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ.1
  have h3 := cv_nonneg (μ := μ) (g := sm μ ρ (τ * s) g) (sm_cont' hρc hρs hgc _)
    (fun X => by
      rw [sm, sm, ← integral_neg_eq_self (fun y => ρ y * g (-X - (τ * s) • y)) μ]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [hρ, smul_neg, show -X - -((τ * s) • y) = -(X - (τ * s) • y) by abel, hg])
    (fun X hX => sm_supp hρs' hgs' (τ * s) hX) S c fun i => τ • x i
  have h4 : ∑ i ∈ S, ∑ j ∈ S, c i * c j * H τ (x i - x j) = τ ^ (p - 1) *
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * cv μ (sm μ ρ (τ * s) g) (τ • x i - τ • x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hH, smul_sub]; ring
  rw [h4]
  exact mul_nonneg (Real.rpow_nonneg hτ0 _) h3

end main

end Cov141

end ConformalPhi4
