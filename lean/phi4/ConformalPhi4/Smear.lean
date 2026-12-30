/-
磨光后的场 `x ↦ φ(τ_x f)`：对 `φ ∈ 𝒮'` 连续、多项式增长，对 `(φ, x)` 联合可测；[1] 的截断测度存在。
-/
import ConformalPhi4.FracGauss2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel WeakConv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Smear

/-- 平移 `(τ_a f)(y) = f(y - a)`。 -/
noncomputable def tr (a : E) (f : 𝓢(E, ℝ)) : 𝓢(E, ℝ) := f.compSubConstCLM ℝ a

lemma tr_apply (a : E) (f : 𝓢(E, ℝ)) (y : E) : tr a f y = f (y - a) := rfl

lemma tr_coe (a : E) (f : 𝓢(E, ℝ)) : (tr a f : E → ℝ) = fun y => f (y - a) := rfl

lemma P_one_add (m : ℕ) (f : 𝓢(E, ℝ)) {k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (y : E) : (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n f y‖ ≤ 2 ^ m * P E m f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, m)) (k := k) (n := n) hk hn f y
  have h1 : (Finset.Iic (m, m)).sup (fun q : ℕ × ℕ => SchwartzMap.seminorm ℝ q.1 q.2) f ≤ P E m f := by
    refine Seminorm.le_def.1 (Finset.sup_mono (f := schwartzSeminormFamily ℝ E ℝ) fun q hq => ?_) f
    obtain ⟨h2, h3⟩ := Prod.le_def.1 (Finset.mem_Iic.1 hq)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    simp only at h2 h3; omega
  exact h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

lemma pow_tri {y z : E} {a : ℝ} (ha : 0 ≤ a) (h : ‖y‖ ≤ ‖z‖ + a) {k m : ℕ} (hk : k ≤ m) : ‖y‖ ^ k ≤ (1 + a) ^ m * (1 + ‖z‖) ^ k := by
  have h1 : ‖y‖ ≤ (1 + a) * (1 + ‖z‖) := by nlinarith [mul_nonneg ha (norm_nonneg z)]
  calc ‖y‖ ^ k ≤ ((1 + a) * (1 + ‖z‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
    _ = (1 + a) ^ k * (1 + ‖z‖) ^ k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk) (by positivity)

/-- 平移的半范数。 -/
lemma tr_bd (m : ℕ) (a : E) (f : 𝓢(E, ℝ)) : P E m (tr a f) ≤ (1 + ‖a‖) ^ m * (2 ^ m * P E m f) := by
  refine P_le (by have := apply_nonneg (P E m) f; positivity) fun k hk n hn y => ?_
  rw [tr_coe, iteratedFDeriv_comp_sub]
  have h1 : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := by simpa using norm_add_le (y - a) a
  calc _ ≤ (1 + ‖a‖) ^ m * (1 + ‖y - a‖) ^ k * ‖iteratedFDeriv ℝ n f (y - a)‖ := mul_le_mul_of_nonneg_right (pow_tri (norm_nonneg a) h1 hk) (norm_nonneg _)
    _ = (1 + ‖a‖) ^ m * ((1 + ‖y - a‖) ^ k * ‖iteratedFDeriv ℝ n f (y - a)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (P_one_add m f hk hn _) (by positivity)

/-- 平移的连续性。 -/
lemma tr_lip (m : ℕ) (a : E) (f : 𝓢(E, ℝ)) : P E m (tr a f - f) ≤ (1 + ‖a‖) ^ m * (2 ^ (m + 1) * P E (m + 1) f) * ‖a‖ := by
  have hP := apply_nonneg (P E (m + 1)) f
  refine P_le (by positivity) fun k hk n hn y => ?_
  have hs := f.smooth (n + 1 : ℕ)
  have e1 : iteratedFDeriv ℝ n (tr a f - f : 𝓢(E, ℝ)) y = iteratedFDeriv ℝ n f (y - a) - iteratedFDeriv ℝ n f y := by
    have h2 : ContDiff ℝ n fun z => f (z - a) := (f.smooth n).comp (contDiff_id.sub contDiff_const)
    have h3 := iteratedFDeriv_sub_apply (x := y) h2.contDiffAt (f.smooth n).contDiffAt
    rw [iteratedFDeriv_comp_sub] at h3
    exact h3
  rw [e1]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) := hs.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  set B := (1 + ‖a‖) ^ m * (2 ^ (m + 1) * P E (m + 1) f) with hB
  have h4 := (convex_segment (𝕜 := ℝ) y (y - a)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (‖y‖ ^ k) • iteratedFDeriv ℝ n f) (C := B)
    (fun z _ => (hd z).const_smul _) (fun z hz => by
      rw [fderiv_const_smul (hd z), norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_fderiv_iteratedFDeriv]
      have h5 : ‖y‖ ≤ ‖z‖ + ‖a‖ := by
        obtain ⟨t, ht0, ht1⟩ := (segment_eq_image' ℝ y (y - a)) ▸ hz
        have : z = y - t • a := by rw [← ht1]; simp [sub_eq_add_neg]
        have h6 : ‖t • a‖ ≤ ‖a‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht0.2
        have h7 : y = z + t • a := by rw [this]; abel
        calc ‖y‖ = ‖z + t • a‖ := by rw [← h7]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      calc _ ≤ (1 + ‖a‖) ^ m * (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) f z‖ := mul_le_mul_of_nonneg_right (pow_tri (norm_nonneg a) h5 hk) (norm_nonneg _)
        _ = (1 + ‖a‖) ^ m * ((1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) f z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (P_one_add (m + 1) f (by omega) (by omega) _) (by positivity))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h4
  refine h4.trans (le_of_eq ?_)
  rw [sub_sub_cancel_left, norm_neg]

/-- 磨光后的场。 -/
noncomputable def fv (f : 𝓢(E, ℝ)) (φ : Field E) (x : E) : ℝ := φ (tr x f)

lemma tr_tr (a b : E) (f : 𝓢(E, ℝ)) : tr a (tr b f) = tr (b + a) f := by
  ext y; simp only [tr_apply]; congr 1; abel

lemma fv_cont (f : 𝓢(E, ℝ)) (φ : Field E) : Continuous (fv f φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨m, N, hφ⟩ := exists_bd φ
  set g := tr x₀ f
  have h1 : ∀ x, ‖fv f φ x - fv f φ x₀‖ ≤ N * ((1 + ‖x - x₀‖) ^ m * (2 ^ (m + 1) * P E (m + 1) g) * ‖x - x₀‖) := fun x => by
    have e : fv f φ x - fv f φ x₀ = φ (tr (x - x₀) g - g) := by
      rw [map_sub, tr_tr, add_sub_cancel]; rfl
    rw [e, Real.norm_eq_abs]
    exact (hφ _).trans (mul_le_mul_of_nonneg_left (tr_lip m _ g) (Nat.cast_nonneg N))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Continuous fun x : E => (N : ℝ) * ((1 + ‖x - x₀‖) ^ m * (2 ^ (m + 1) * P E (m + 1) g) * ‖x - x₀‖) := by fun_prop
  have h3 := h2.tendsto x₀
  rw [sub_self, norm_zero, mul_zero, mul_zero] at h3
  exact squeeze_zero (fun _ => norm_nonneg _) h1 h3

/-- 多项式增长。 -/
lemma fv_bd (f : 𝓢(E, ℝ)) (φ : Field E) : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |fv f φ x| ≤ C * (1 + ‖x‖) ^ m := by
  obtain ⟨m, N, hφ⟩ := exists_bd φ
  refine ⟨m, N * (2 ^ m * P E m f), by have := apply_nonneg (P E m) f; positivity, fun x => ?_⟩
  refine (hφ _).trans ((mul_le_mul_of_nonneg_left (tr_bd m x f) (Nat.cast_nonneg N)).trans (le_of_eq (by ring)))

/-- 联合可测。 -/
lemma fv_meas (f : 𝓢(E, ℝ)) : Measurable (Function.uncurry (fv f : Field E → E → ℝ)) := by
  have h1 : Measurable (Function.uncurry fun (x : E) (φ : Field E) => fv f φ x) :=
    measurable_uncurry_of_continuous_of_measurable (fun φ => fv_cont f φ) (fun x => (cont_ev (tr x f)).measurable)
  exact h1.comp measurable_swap

/-- 到 `𝒮'` 的映射可测的判据。 -/
lemma meas_Field {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Field E} (h : ∀ f, Measurable fun ω => T ω f) : Measurable T := by
  have h1 : @Measurable Ω (Field E) _ (cyl E) T := measurable_comap_iff.2 (measurable_pi_lambda _ h)
  intro s hs
  have h2 : MeasurableSet[cyl E] s := borel_eq (E := E) ▸ hs
  exact h1 h2

/-- 多项式增长的连续函数给出缓增分布。 -/
noncomputable def ofFun (h : E → ℝ) (hc : Continuous h) (hb : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) : Field E :=
  have hd : ∃ (M : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (f : 𝓢(E, ℝ)), Integrable (fun x => h x * f x) ∧ |∫ x, h x * f x| ≤ K * P E M f := by
    obtain ⟨m, C, hC, hb⟩ := hb
    set d := Module.finrank ℝ E + 1
    have hd1 : (Module.finrank ℝ E : ℝ) < (d : ℝ) := by push_cast [d]; linarith
    refine ⟨m + d, C * 2 ^ (m + d) * ∫ x : E, (1 + ‖x‖) ^ (-(d : ℝ)), by positivity, fun f => ?_⟩
    have h1 : ∀ x, ‖h x * f x‖ ≤ C * 2 ^ (m + d) * P E (m + d) f * (1 + ‖x‖) ^ (-(d : ℝ)) := fun x => by
      have h0 : 0 < 1 + ‖x‖ := by positivity
      have h2 := P_decay (m + d) f x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc _ ≤ C * (1 + ‖x‖) ^ m * (2 ^ (m + d) * P E (m + d) f * (1 + ‖x‖) ^ (-((m + d : ℕ) : ℝ))) := mul_le_mul (hb x) h2 (abs_nonneg _) (by positivity)
        _ = C * 2 ^ (m + d) * P E (m + d) f * ((1 + ‖x‖) ^ (m : ℝ) * (1 + ‖x‖) ^ (-((m + d : ℕ) : ℝ))) := by rw [Real.rpow_natCast]; ring
        _ = _ := by rw [← Real.rpow_add h0]; congr 2; push_cast; ring
    have i1 := (integrable_one_add_norm (E := E) (μ := volume) hd1).const_mul (C * 2 ^ (m + d) * P E (m + d) f)
    refine ⟨i1.mono' (hc.mul f.continuous).aestronglyMeasurable (ae_of_all _ h1), ?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i1 (ae_of_all _ h1)).trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  let l : 𝓢(E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, h x * f x
      map_add' := fun f g => by
        obtain ⟨M, K, -, h1⟩ := hd
        rw [← integral_add (h1 f).1 (h1 g).1]
        exact integral_congr_ae (ae_of_all _ fun x => by show h x * (f x + g x) = _; ring)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by show h x * (c * f x) = _; ring) }
  (⟨l, by
    obtain ⟨M, K, hK, h1⟩ := hd
    refine continuous_of_continuousAt_zero l ?_
    have h4 : Tendsto (fun f : 𝓢(E, ℝ) => K * P E M f) (𝓝 0) (𝓝 0) := by
      have := ((P_cont (E := E) M).const_mul K).tendsto 0
      rwa [map_zero, mul_zero] at this
    rw [ContinuousAt, map_zero]
    exact squeeze_zero_norm (fun f => (h1 f).2) h4⟩ : 𝓢(E, ℝ) →L[ℝ] ℝ)

lemma ofFun_apply {h : E → ℝ} (hc : Continuous h) (hb : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) (f : 𝓢(E, ℝ)) : ofFun h hc hb f = ∫ x, h x * f x := rfl

end Smear

end ConformalPhi4
