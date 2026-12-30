/-
定理 D 第 3 条的一部分：指数矩有限 ⟹ 由矩决定。
另证：猜想 1 的极限存在 ⟹ `ν` 是概率测度。所以 `Phi4Inputs` 的 `determined`、`prob` 两个字段是多余的。
-/
import ConformalPhi4.FieldBorel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep

namespace Determined

/-- `|e^{ix} - ∑_{n<N} (ix)^n/n!| ≤ |x|^N/N!`。 -/
lemma exp_rem (N : ℕ) (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - ∑ n ∈ Finset.range N, (x * Complex.I) ^ n / n.factorial‖ ≤ |x| ^ N / N.factorial := by
  induction N generalizing x with
  | zero => simp [Complex.norm_exp_ofReal_mul_I]
  | succ N ih =>
    set r : ℕ → ℝ → ℂ := fun N x => Complex.exp (x * Complex.I) -
      ∑ n ∈ Finset.range N, (x * Complex.I) ^ n / n.factorial with hr
    have hd : ∀ x : ℝ, HasDerivAt (r (N + 1)) (Complex.I * r N x) x := by
      intro x
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
      have h1 := h0.cexp
      have h2 : HasDerivAt (fun x : ℝ => ∑ n ∈ Finset.range (N + 1), ((x : ℂ) * Complex.I) ^ n / n.factorial)
          (∑ n ∈ Finset.range (N + 1), (n * ((x : ℂ) * Complex.I) ^ (n - 1) * Complex.I) / n.factorial) x :=
        HasDerivAt.fun_sum fun n _ => (h0.pow n).div_const _
      refine (h1.sub h2).congr_deriv ?_
      rw [Finset.sum_range_succ', hr]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
      rw [mul_sub, Finset.mul_sum, mul_comm Complex.I]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Nat.factorial_succ]; push_cast
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
    have h00 : r (N + 1) 0 = 0 := by
      simp only [hr]; rw [Finset.sum_range_succ']; simp
    have hc : Continuous (r N) := by simp only [hr]; fun_prop
    have h3 : r (N + 1) x = ∫ t in (0 : ℝ)..x, Complex.I * r N t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_const.mul hc).intervalIntegrable _ _), h00, sub_zero]
    change ‖r (N + 1) x‖ ≤ _
    rw [h3]
    have h4 : ∀ t : ℝ, ‖Complex.I * r N t‖ ≤ |t| ^ N / N.factorial := fun t => by
      rw [norm_mul, Complex.norm_I, one_mul]; exact ih t
    have h5 : ∀ y : ℝ, 0 ≤ y → ∫ t in (0 : ℝ)..y, |t| ^ N / N.factorial = y ^ (N + 1) / (N + 1).factorial := by
      intro y hy
      have : ∫ t in (0 : ℝ)..y, |t| ^ N / N.factorial = ∫ t in (0 : ℝ)..y, t ^ N / N.factorial := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hy] at ht
        beta_reduce; rw [abs_of_nonneg ht.1]
      rw [this, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      field_simp; simp
    have hcg : Continuous fun t : ℝ => |t| ^ N / (N.factorial : ℝ) := by fun_prop
    rcases le_total 0 x with hx | hx
    · refine (intervalIntegral.norm_integral_le_of_norm_le hx (Eventually.of_forall fun t _ => h4 t)
        (hcg.intervalIntegrable _ _)).trans ?_
      rw [h5 x hx, abs_of_nonneg hx]
    · rw [intervalIntegral.integral_symm, norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le hx (Eventually.of_forall fun t _ => h4 t)
        (hcg.intervalIntegrable _ _)).trans ?_
      have h6 : ∫ t in x..0, |t| ^ N / (N.factorial : ℝ) = ∫ t in (0 : ℝ)..(-x), |t| ^ N / (N.factorial : ℝ) := by
        have := intervalIntegral.integral_comp_neg (a := x) (b := 0) fun t : ℝ => |t| ^ N / (N.factorial : ℝ)
        simpa using this
      rw [h6, h5 (-x) (by linarith), abs_of_nonpos hx]

/-- 与 Taylor 和之差由偶数阶矩控制。 -/
lemma taylor_dist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hYm : ∀ n : ℕ, Integrable (fun ω => Y ω ^ n) P) (N : ℕ) :
    ‖∫ ω, Complex.exp (Y ω * Complex.I) ∂P -
      ∑ n ∈ Finset.range (2 * N), ((∫ ω, Y ω ^ n ∂P : ℝ) : ℂ) * Complex.I ^ n / n.factorial‖ ≤
      ∫ ω, Y ω ^ (2 * N) / (2 * N).factorial ∂P := by
  have i1 : Integrable (fun ω => Complex.exp (Y ω * Complex.I)) P :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have i2 : ∀ n : ℕ, Integrable (fun ω => ((Y ω : ℂ) * Complex.I) ^ n / n.factorial) P := fun n => by
    have := ((hYm n).ofReal (𝕜 := ℂ)).mul_const (Complex.I ^ n / n.factorial)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [mul_pow, Complex.coe_algebraMap, Complex.ofReal_pow, mul_div_assoc]
  have e : ∑ n ∈ Finset.range (2 * N), ((∫ ω, Y ω ^ n ∂P : ℝ) : ℂ) * Complex.I ^ n / n.factorial =
      ∫ ω, ∑ n ∈ Finset.range (2 * N), ((Y ω : ℂ) * Complex.I) ^ n / n.factorial ∂P := by
    rw [integral_finsetSum _ fun n _ => i2 n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_complex_ofReal, mul_div_assoc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [mul_pow, Complex.ofReal_pow, mul_div_assoc]
  rw [e, ← integral_sub i1 (integrable_finsetSum _ fun n _ => i2 n)]
  refine norm_integral_le_of_norm_le ((hYm (2 * N)).div_const _) (Eventually.of_forall fun ω => ?_)
  refine (exp_rem (2 * N) (Y ω)).trans (le_of_eq ?_)
  rw [pow_mul |Y ω|, sq_abs, ← pow_mul]

/-- 一维：`X` 的指数矩有限，`X'` 的各阶矩与 `X` 相同，则特征函数在 `1` 处相同。 -/
theorem char_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → ℝ} {X' : Ω' → ℝ} (hX : Measurable X)
    (hX' : Measurable X') (h1 : Integrable (fun ω => Real.exp (X ω)) P) (h2 : Integrable (fun ω => Real.exp (-X ω)) P)
    (hm : ∀ n : ℕ, Integrable (fun ω => X' ω ^ n) P') (hmX : ∀ n : ℕ, Integrable (fun ω => X ω ^ n) P)
    (he : ∀ n : ℕ, ∫ ω, X' ω ^ n ∂P' = ∫ ω, X ω ^ n ∂P) :
    ∫ ω, Complex.exp (X' ω * Complex.I) ∂P' = ∫ ω, Complex.exp (X ω * Complex.I) ∂P := by
  -- 偶数阶矩的界
  have hE : Integrable (fun ω => Real.exp (X ω) + Real.exp (-X ω)) P := h1.add h2
  have hs : Tendsto (fun N : ℕ => ∫ ω, X ω ^ (2 * N) / (2 * N).factorial ∂P) atTop (𝓝 0) := by
    have hp : ∀ (N : ℕ) (t : ℝ), 0 ≤ t ^ (2 * N) / (2 * N).factorial := fun N t => by
      rw [pow_mul]; positivity
    have hb : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∫ ω, X ω ^ (2 * n) / (2 * n).factorial ∂P ≤
        ∫ ω, (Real.exp (X ω) + Real.exp (-X ω)) ∂P := by
      intro N
      rw [← integral_finsetSum _ fun n _ => (hmX (2 * n)).div_const _]
      refine integral_mono (integrable_finsetSum _ fun n _ => (hmX (2 * n)).div_const _) hE fun ω => ?_
      have h3 : ∑ n ∈ Finset.range N, X ω ^ (2 * n) / ((2 * n).factorial : ℝ) ≤ Real.exp |X ω| := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (abs_nonneg (X ω)) (2 * N))
        have h4 : ∑ n ∈ Finset.range N, X ω ^ (2 * n) / ((2 * n).factorial : ℝ) =
            ∑ n ∈ (Finset.range N).image (fun n => 2 * n), |X ω| ^ n / (n.factorial : ℝ) := by
          rw [Finset.sum_image fun a _ b _ h => by simpa using h]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [pow_mul |X ω|, sq_abs, ← pow_mul]
        rw [h4]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
        rw [Finset.mem_range] at ha ⊢; omega
      refine h3.trans ?_
      rcases abs_cases (X ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · have := Real.exp_pos (-X ω); linarith
      · have := Real.exp_pos (X ω); linarith
    exact (summable_of_sum_range_le (fun N => integral_nonneg fun ω => hp N _) hb).tendsto_atTop_zero
  have h5 : ∀ N : ℕ, ‖∫ ω, Complex.exp (X' ω * Complex.I) ∂P' - ∫ ω, Complex.exp (X ω * Complex.I) ∂P‖ ≤
      2 * ∫ ω, X ω ^ (2 * N) / (2 * N).factorial ∂P := by
    intro N
    have a1 := taylor_dist hX' hm N
    have a2 := taylor_dist hX hmX N
    simp only [he] at a1
    rw [integral_div, he, ← integral_div] at a1
    have := norm_sub_le_norm_sub_add_norm_sub (∫ ω, Complex.exp (X' ω * Complex.I) ∂P')
      (∑ n ∈ Finset.range (2 * N), ((∫ ω, X ω ^ n ∂P : ℝ) : ℂ) * Complex.I ^ n / n.factorial)
      (∫ ω, Complex.exp (X ω * Complex.I) ∂P)
    rw [norm_sub_rev (∑ n ∈ Finset.range (2 * N), ((∫ ω, X ω ^ n ∂P : ℝ) : ℂ) * Complex.I ^ n / n.factorial)] at this
    linarith
  have h6 := ge_of_tendsto' (hs.const_mul 2) h5
  rw [mul_zero] at h6
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)

/-- 指数矩有限则各阶矩有限。 -/
lemma moments_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X)
    (h1 : Integrable (fun ω => Real.exp (X ω)) P) (h2 : Integrable (fun ω => Real.exp (-X ω)) P) (n : ℕ) :
    Integrable (fun ω => X ω ^ n) P := by
  refine ((h1.add h2).const_mul (n.factorial : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
  have h3 := Real.pow_div_factorial_le_exp |X ω| (abs_nonneg _) n
  have h4 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ h4] at h3
  rw [Real.norm_eq_abs, abs_pow]
  refine h3.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ h4.le
  change _ ≤ Real.exp (X ω) + Real.exp (-X ω)
  rcases abs_cases (X ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · have := Real.exp_pos (-X ω); linarith
  · have := Real.exp_pos (X ω); linarith

section dense

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 紧支的 Schwartz 函数稠密。 -/
theorem exists_cs (f : 𝓢(E, ℝ)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E, ℝ), HasCompactSupport g ∧ P E m (f - g) ≤ ε := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := χ.contDiff
  set ψ : E → ℝ := fun x => 1 - χ x with hψ
  have hψc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.sub hχ
  -- `ψ` 的各阶导数有界
  have hb : ∀ i : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (hχ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
    refine ⟨1 + M, fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ i ψ x = iteratedFDeriv ℝ i (fun _ : E => (1 : ℝ)) x - iteratedFDeriv ℝ i χ x :=
      iteratedFDeriv_sub_apply contDiff_const.contDiffAt (hχ.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hM x))
    rcases i with - | i
    · simp
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  choose M hM using hb
  set M₀ : ℝ := ∑ i ∈ Finset.range (m + 1), |M i| with hM₀
  have hMle : ∀ i ≤ m, M i ≤ M₀ := fun i hi => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have hM₀0 : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 2 ^ m * M₀ * P E (m + 1) f with hB
  have hB0 : 0 ≤ B := by have := apply_nonneg (P E (m + 1)) f; positivity
  set R : ℝ := B / ε + 1 with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ B / ε := by positivity
                         linarith
  have hR0 : 0 < R := by linarith
  set F : E → ℝ := fun x => χ (R⁻¹ • x) * f x with hF
  have hFc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := (hχ.comp (contDiff_const_smul _)).mul (f.smooth ⊤)
  have hFs : HasCompactSupport F := by
    have h1 : HasCompactSupport fun x : E => χ (R⁻¹ • x) :=
      χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR0.ne'))
    exact h1.mul_right
  refine ⟨hFs.toSchwartzMap hFc, hFs, P_le hε.le fun k hk n hn x => ?_⟩
  have e1 : (⇑(f - hFs.toSchwartzMap hFc) : E → ℝ) = fun x => ψ (R⁻¹ • x) * f x := by
    funext x
    change f x - χ (R⁻¹ • x) * f x = (1 - χ (R⁻¹ • x)) * f x
    ring
  rw [e1]
  by_cases hx : ‖x‖ < R
  · have h1 : (fun x => ψ (R⁻¹ • x) * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : E) R by simpa using hx)] with y hy
      have h2 : χ (R⁻¹ • y) = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR0]
        have : ‖y‖ < R := by simpa using hy
        change R⁻¹ * ‖y‖ ≤ 1
        rw [inv_mul_le_iff₀ hR0]; linarith)
      simp only [hψ, h2, sub_self, zero_mul]
    rw [(h1.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero]
    simp [hε.le]
  · rw [not_lt] at hx
    have hψR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E => ψ (R⁻¹ • x) := hψc.comp (contDiff_const_smul _)
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hψR (f.smooth ⊤) x (n := n) (by exact_mod_cast le_top)
    have h2 : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun x : E => ψ (R⁻¹ • x)) x‖ ≤ M₀ := fun i hi => by
      rw [iteratedFDeriv_comp_const_smul _ (hψc.of_le (by exact_mod_cast le_top)), norm_smul, norm_pow, norm_inv,
        Real.norm_eq_abs, abs_of_pos hR0]
      have h3 : R⁻¹ ^ i ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR1)
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans ((hM i _).trans (hMle i hi))
    have h4 : R * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ψ (R⁻¹ • x) * f x) x‖) ≤ B := by
      calc R * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ψ (R⁻¹ • x) * f x) x‖)
          ≤ ‖x‖ * (‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun x : E => ψ (R⁻¹ • x)) x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖) := by gcongr
        _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i (fun x : E => ψ (R⁻¹ • x)) x‖ *
              (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖)) := by
            rw [← mul_assoc, ← pow_succ', Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (M₀ * P E (m + 1) f) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            exact mul_le_mul_of_nonneg_left (mul_le_mul (h2 i (by omega)) (le_P (by omega) (by omega) f x)
              (by positivity) hM₀0) (Nat.cast_nonneg _)
        _ = 2 ^ n * (M₀ * P E (m + 1) f) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
        _ ≤ B := by
            rw [hB, mul_assoc]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn)
              (mul_nonneg hM₀0 (apply_nonneg _ _))
    have h5 : B ≤ R * ε := by rw [hR, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
    exact le_of_mul_le_mul_left (h4.trans h5) hR0

/-- 每个 `f ∈ 𝒮` 是紧支的 `g_j` 的极限，对每个 `φ` 有 `φ(g_j) → φ(f)`。 -/
theorem exists_cs_seq (f : 𝓢(E, ℝ)) : ∃ g : ℕ → 𝓢(E, ℝ), (∀ j, HasCompactSupport (g j)) ∧
    ∀ φ : Field E, Tendsto (fun j => φ (g j)) atTop (𝓝 (φ f)) := by
  choose g hg hgε using fun j : ℕ => exists_cs f j (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨g, hg, fun φ => ?_⟩
  obtain ⟨m, N, hφ⟩ := FieldBorel.exists_bd φ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j : ℕ => (N : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (N : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [norm_sub_rev, ← map_sub, Real.norm_eq_abs]
  exact (hφ _).trans (mul_le_mul_of_nonneg_left ((P_mono hj _).trans (hgε j)) (Nat.cast_nonneg N))

/-- 只需对紧支的试验函数比较特征泛函。 -/
theorem ext_charFun_cs {ν ν' : Measure (Field E)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : ∀ f : 𝓢(E, ℝ), HasCompactSupport f → ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν =
      ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν') : ν = ν' := by
  refine FieldBorel.ext_charFun fun f => ?_
  obtain ⟨g, hg, hgφ⟩ := exists_cs_seq f
  have key : ∀ (μ : Measure (Field E)) [IsProbabilityMeasure μ],
      Tendsto (fun j => ∫ φ : Field E, Complex.exp (φ (g j) * Complex.I) ∂μ) atTop
        (𝓝 (∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂μ)) := by
    intro μ _
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => ?_) (integrable_const _)
      (fun j => Eventually.of_forall fun φ => by rw [Complex.norm_exp_ofReal_mul_I]) (Eventually.of_forall fun φ => ?_)
    · have := (FieldBorel.cont_ev (g j)).measurable
      exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp this).mul_const _)).aestronglyMeasurable
    · exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp (hgφ φ)
  exact tendsto_nhds_unique (key ν) (by simpa only [h _ (hg _)] using key ν')

/-- **由矩决定**：对紧支的 `f` 指数矩有限就够。 -/
theorem momentDetermined {ν : Measure (Field E)} [IsProbabilityMeasure ν]
    (h : ∀ f : 𝓢(E, ℝ), HasCompactSupport f → Integrable (fun φ : Field E => Real.exp (φ f)) ν) :
    MomentDetermined ν := by
  intro ν' _ hm
  refine ext_charFun_cs fun f hf => ?_
  have mf := (FieldBorel.cont_ev f).measurable
  have h1 := h f hf
  have h2 : Integrable (fun φ : Field E => Real.exp (-φ f)) ν := by
    have := h (-f) hf.neg
    simpa only [map_neg] using this
  have h3 : ∀ n : ℕ, Integrable (fun φ : Field E => φ f ^ n) ν' ∧
      ∫ φ : Field E, φ f ^ n ∂ν' = ∫ φ : Field E, φ f ^ n ∂ν := fun n => by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hm n fun _ => f
  exact char_eq mf mf h1 h2 (fun n => (h3 n).1) (moments_of_exp mf h1 h2) fun n => (h3 n).2

end dense

end Determined

end ConformalPhi4
