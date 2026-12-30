/-
`𝒮'(ℝ^d)` 上高斯测度的存在：由有限个独立高斯变量的随机分布取弱极限。
-/
import ConformalPhi4.Tight
import ConformalPhi4.L2Ker
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel WeakConv

namespace Minlos

/-- `n` 个独立的标准正态变量。 -/
noncomputable def gn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (gn n) := by unfold gn; infer_instance

/-- 线性组合的特征函数。 -/
lemma gn_char {n : ℕ} (c : Fin n → ℝ) : ∫ ξ, Complex.exp (((∑ i, ξ i * c i : ℝ) : ℂ) * Complex.I) ∂(gn n) = Complex.exp (-((∑ i, c i ^ 2 : ℝ) : ℂ) / 2) := by
  have h1 : ∀ ξ : Fin n → ℝ, Complex.exp (((∑ i, ξ i * c i : ℝ) : ℂ) * Complex.I) = ∏ i, Complex.exp ((c i : ℂ) * (ξ i : ℂ) * Complex.I) := fun ξ => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h1]
  rw [gn, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (x : ℝ) => Complex.exp ((c i : ℂ) * (x : ℂ) * Complex.I))]
  have h2 : ∀ i, ∫ x : ℝ, Complex.exp ((c i : ℂ) * (x : ℂ) * Complex.I) ∂(gaussianReal 0 1) = Complex.exp (-((c i : ℂ) ^ 2) / 2) := fun i => by
    rw [← charFun_apply_real, charFun_gaussianReal]; congr 1; push_cast; ring
  simp only [h2]
  rw [← Complex.exp_sum]; congr 1; push_cast; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lin_meas {n : ℕ} (c : Fin n → ℝ) : Measurable fun ξ : Fin n → ℝ => ∑ i, ξ i * c i :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _

/-- 线性组合的分布。 -/
lemma gn_law {n : ℕ} (c : Fin n → ℝ) : (gn n).map (fun ξ => ∑ i, ξ i * c i) = gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  have := Measure.isProbabilityMeasure_map (μ := gn n) (lin_meas c).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal, integral_map (lin_meas c).aemeasurable (by fun_prop)]
  have h := gn_char fun i => t * c i
  have e : ∀ ξ : Fin n → ℝ, ((∑ i, ξ i * (t * c i) : ℝ) : ℂ) = (t : ℂ) * ((∑ i, ξ i * c i : ℝ) : ℂ) := fun ξ => by
    rw [← Complex.ofReal_mul, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e] at h
  rw [h]; congr 1
  have h0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.coe_toNNReal _ h0]
  push_cast; ring

/-- 一阶绝对矩。 -/
lemma gn_abs {n : ℕ} (c : Fin n → ℝ) : ∫⁻ ξ, ENNReal.ofReal |∑ i, ξ i * c i| ∂(gn n) ≤ ENNReal.ofReal ((1 + ∑ i, c i ^ 2) / 2) := by
  have h0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set V : ℝ≥0 := (∑ i, c i ^ 2).toNNReal with hV
  have e1 : ∫⁻ ξ, ENNReal.ofReal |∑ i, ξ i * c i| ∂(gn n) = ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂(gaussianReal 0 V) := by
    rw [← gn_law c, lintegral_map (continuous_abs.measurable.ennreal_ofReal) (lin_meas c)]
  have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 V) := memLp_id_gaussianReal 2
  have e2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 V) = V := by
    have h3 := variance_fun_id_gaussianReal (μ := 0) (v := V)
    rw [variance_eq_sub h2, integral_id_gaussianReal] at h3
    simpa using h3
  have i2 : Integrable (fun x : ℝ => (1 + x ^ 2) / 2) (gaussianReal 0 V) := ((integrable_const 1).add h2.integrable_sq).div_const 2
  rw [e1]
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (show |x| ≤ (1 + x ^ 2) / 2 by nlinarith [sq_nonneg (|x| - 1), sq_abs x])).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x => by positivity), integral_div, integral_add (integrable_const 1) h2.integrable_sq, e2, hV, Real.coe_toNNReal _ h0, integral_const, probReal_univ, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 高斯测度存在的数据。 -/
structure GD (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  v : 𝓢(E, ℝ) →ₗ[ℝ] H
  C : ℝ
  m : ℕ
  v_bd : ∀ f, ‖v f‖ ≤ C * P E m f
  u₁ : E → H
  u₂ : E → H
  D₁ : 𝓢(E, ℝ) → E → ℝ
  D₂ : 𝓢(E, ℝ) → E → ℝ
  c₀ : ℝ
  q : ℝ
  hq : (Module.finrank ℝ E : ℝ) < q
  C0 : 0 ≤ C
  rep : ∀ e f, ⟪e, v f⟫ = ∫ y, (⟪e, u₁ y⟫ * D₁ f y + ⟪e, u₂ y⟫ * D₂ f y)
  um₁ : ∀ e, Measurable fun y => ⟪e, u₁ y⟫
  um₂ : ∀ e, Measurable fun y => ⟪e, u₂ y⟫
  ub₁ : ∀ y, ‖u₁ y‖ ≤ c₀
  ub₂ : ∀ y, ‖u₂ y‖ ≤ c₀
  Db₁ : ∀ f y, |D₁ f y| ≤ C * P E m f * (1 + ‖y‖) ^ (-q)
  Db₂ : ∀ f y, |D₂ f y| ≤ C * P E m f * (1 + ‖y‖) ^ (-q)
  Dm₁ : ∀ f, Measurable (D₁ f)
  Dm₂ : ∀ f, Measurable (D₂ f)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- `f ↦ ⟪e, v f⟫` 是缓增分布。 -/
noncomputable def GD.cv (G : GD E H) (e : H) : Field E :=
  (⟨(innerₛₗ ℝ e).comp G.v, by
    refine continuous_of_continuousAt_zero ((innerₛₗ ℝ e).comp G.v) ?_
    have h4 : Tendsto (fun f : 𝓢(E, ℝ) => ‖e‖ * (G.C * P E G.m f)) (𝓝 0) (𝓝 0) := by
      have := (((P_cont (E := E) G.m).const_mul G.C).const_mul ‖e‖).tendsto 0
      rwa [map_zero, mul_zero, mul_zero] at this
    rw [ContinuousAt, map_zero]
    exact squeeze_zero_norm (fun f => (norm_inner_le_norm e (G.v f)).trans (mul_le_mul_of_nonneg_left (G.v_bd f) (norm_nonneg _))) h4⟩ : 𝓢(E, ℝ) →L[ℝ] ℝ)

/-- **高斯测度的存在（Minlos）。** -/
theorem GD.exists_gauss (G : GD E H) : ∃ μ : Measure (Field E), IsProbabilityMeasure μ ∧
    ∀ f : 𝓢(E, ℝ), ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂μ = Complex.exp (-((‖G.v f‖ ^ 2 : ℝ) : ℂ) / 2) := by
  obtain ⟨b, hb⟩ := Flow.FC.ex_frame H
  set Φ : (n : ℕ) → (Fin n → ℝ) → Field E := fun n ξ => ∑ i, ξ i • G.cv (b i) with hΦ
  have hΦv : ∀ n ξ f, Φ n ξ f = ∑ i, ξ i * ⟪b i, G.v f⟫ := fun n ξ f => by
    let e : Field E →+ ℝ := { toFun := fun φ => φ f, map_zero' := rfl, map_add' := fun _ _ => rfl }
    show e (∑ i, ξ i • G.cv (b i)) = _
    rw [map_sum]; rfl
  have hΦc : ∀ n, Continuous (Φ n) := fun n => continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  have hΦm : ∀ n, Measurable (Φ n) := fun n => (hΦc n).measurable
  have hbs : ∀ (n : ℕ) (x : H), ∑ i : Fin n, ⟪b i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := fun n x => by
    rw [Fin.sum_univ_eq_sum_range (fun i => ⟪b i, x⟫ ^ 2) n]
    exact sum_le_hasSum _ (fun i _ => sq_nonneg _) (hb x)
  have hp : ∀ n, IsProbabilityMeasure ((gn n).map (Φ n)) := fun n => Measure.isProbabilityMeasure_map (hΦm n).aemeasurable
  set Ψ₁ : (n : ℕ) → (Fin n → ℝ) → E → ℝ := fun n ξ y => ∑ i, ξ i * ⟪b i, G.u₁ y⟫ with hΨ₁
  set Ψ₂ : (n : ℕ) → (Fin n → ℝ) → E → ℝ := fun n ξ y => ∑ i, ξ i * ⟪b i, G.u₂ y⟫ with hΨ₂
  have m1 : ∀ n, Measurable (Function.uncurry (Ψ₁ n)) := fun n => Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul ((G.um₁ _).comp measurable_snd)
  have m2 : ∀ n, Measurable (Function.uncurry (Ψ₂ n)) := fun n => Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul ((G.um₂ _).comp measurable_snd)
  have hq := G.hq
  have hC := G.C0
  -- 可积性
  have iw : Integrable fun y : E => (1 + ‖y‖) ^ (-G.q) := integrable_one_add_norm hq
  have hb1 : ∀ (i : ℕ) (u : E → H), (∀ y, ‖u y‖ ≤ G.c₀) → ∀ y, |⟪b i, u y⟫| ≤ ‖b i‖ * G.c₀ := fun i u hu y =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _))
  have i1 : ∀ (i : ℕ) f, Integrable fun y => ⟪b i, G.u₁ y⟫ * G.D₁ f y := fun i f =>
    (iw.const_mul (‖b i‖ * G.c₀ * (G.C * P E G.m f))).mono' (((G.um₁ _).mul (G.Dm₁ f)).aestronglyMeasurable) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ ‖b i‖ * G.c₀ * (G.C * P E G.m f * (1 + ‖y‖) ^ (-G.q)) := mul_le_mul (hb1 i _ G.ub₁ y) (G.Db₁ f y) (abs_nonneg _) ((abs_nonneg _).trans (hb1 i _ G.ub₁ y))
        _ = _ := by ring)
  have i2 : ∀ (i : ℕ) f, Integrable fun y => ⟪b i, G.u₂ y⟫ * G.D₂ f y := fun i f =>
    (iw.const_mul (‖b i‖ * G.c₀ * (G.C * P E G.m f))).mono' (((G.um₂ _).mul (G.Dm₂ f)).aestronglyMeasurable) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ ‖b i‖ * G.c₀ * (G.C * P E G.m f * (1 + ‖y‖) ^ (-G.q)) := mul_le_mul (hb1 i _ G.ub₂ y) (G.Db₂ f y) (abs_nonneg _) ((abs_nonneg _).trans (hb1 i _ G.ub₂ y))
        _ = _ := by ring)
  -- 表示
  have hrep : ∀ n ξ f, |Φ n ξ f| ≤ ∫ y, |(|Ψ₁ n ξ y| + |Ψ₂ n ξ y|)| * |(|G.D₁ f y| + |G.D₂ f y|)| := fun n ξ f => by
    have j1 : ∀ i : Fin n, Integrable fun y => ξ i * (⟪b i, G.u₁ y⟫ * G.D₁ f y + ⟪b i, G.u₂ y⟫ * G.D₂ f y) := fun i => ((i1 i f).add (i2 i f)).const_mul _
    have e1 : Φ n ξ f = ∫ y, (Ψ₁ n ξ y * G.D₁ f y + Ψ₂ n ξ y * G.D₂ f y) := by
      rw [hΦv]
      have : ∀ i : Fin n, ξ i * ⟪b i, G.v f⟫ = ∫ y, ξ i * (⟪b i, G.u₁ y⟫ * G.D₁ f y + ⟪b i, G.u₂ y⟫ * G.D₂ f y) := fun i => by rw [G.rep, integral_const_mul]
      rw [Finset.sum_congr rfl fun i _ => this i, ← integral_finset_sum _ fun i _ => j1 i]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hΨ₁, hΨ₂, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have mΨ₁ : Measurable (Ψ₁ n ξ) := (m1 n).comp measurable_prodMk_left
    have mΨ₂ : Measurable (Ψ₂ n ξ) := (m2 n).comp measurable_prodMk_left
    have bd : ∀ (u : E → H), (∀ y, ‖u y‖ ≤ G.c₀) → ∀ y, |∑ i : Fin n, ξ i * ⟪b i, u y⟫| ≤ ∑ i : Fin n, |ξ i| * (‖b i‖ * G.c₀) := fun u hu y =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb1 i u hu y) (abs_nonneg _))
    set K := ∑ i : Fin n, |ξ i| * (‖b i‖ * G.c₀) with hK
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (bd _ G.ub₁ 0)
    have j2 : Integrable fun y => |(|Ψ₁ n ξ y| + |Ψ₂ n ξ y|)| * |(|G.D₁ f y| + |G.D₂ f y|)| := by
      refine (iw.const_mul ((K + K) * (2 * (G.C * P E G.m f)))).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((continuous_abs.measurable.comp ((continuous_abs.measurable.comp mΨ₁).add (continuous_abs.measurable.comp mΨ₂))).mul
          (continuous_abs.measurable.comp ((continuous_abs.measurable.comp (G.Dm₁ f)).add (continuous_abs.measurable.comp (G.Dm₂ f))))).aestronglyMeasurable
      · have a1 : |(|Ψ₁ n ξ y| + |Ψ₂ n ξ y|)| ≤ K + K := by rw [abs_of_nonneg (by positivity)]; exact add_le_add (bd _ G.ub₁ y) (bd _ G.ub₂ y)
        have a2 : |(|G.D₁ f y| + |G.D₂ f y|)| ≤ 2 * (G.C * P E G.m f) * (1 + ‖y‖) ^ (-G.q) := by rw [abs_of_nonneg (by positivity)]; linarith [G.Db₁ f y, G.Db₂ f y]
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        refine (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    rw [e1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le j2 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |Ψ₁ n ξ y| + |Ψ₂ n ξ y|), abs_of_nonneg (by positivity : 0 ≤ |G.D₁ f y| + |G.D₂ f y|)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := abs_nonneg (Ψ₁ n ξ y); have := abs_nonneg (Ψ₂ n ξ y); have := abs_nonneg (G.D₁ f y); have := abs_nonneg (G.D₂ f y)
    nlinarith [mul_nonneg (abs_nonneg (Ψ₁ n ξ y)) (abs_nonneg (G.D₂ f y)), mul_nonneg (abs_nonneg (Ψ₂ n ξ y)) (abs_nonneg (G.D₁ f y))]
  -- 矩
  have hmom : ∀ n y, ∫⁻ ξ, ENNReal.ofReal |(|Ψ₁ n ξ y| + |Ψ₂ n ξ y|)| ∂(gn n) ≤ ENNReal.ofReal ((1 + G.c₀ ^ 2) * (1 + ‖y‖) ^ (0 : ℝ)) := fun n y => by
    have a0 : ∀ (u : E → H), (∀ y, ‖u y‖ ≤ G.c₀) → ∫⁻ ξ, ENNReal.ofReal |∑ i : Fin n, ξ i * ⟪b i, u y⟫| ∂(gn n) ≤ ENNReal.ofReal ((1 + G.c₀ ^ 2) / 2) := fun u hu =>
      (gn_abs fun i : Fin n => ⟪b i, u y⟫).trans (ENNReal.ofReal_le_ofReal (by
        have := hbs n (u y); have := pow_le_pow_left₀ (norm_nonneg _) (hu y) 2; linarith))
    have e1 : ∀ ξ, ENNReal.ofReal |(|Ψ₁ n ξ y| + |Ψ₂ n ξ y|)| = ENNReal.ofReal |Ψ₁ n ξ y| + ENNReal.ofReal |Ψ₂ n ξ y| := fun ξ => by
      rw [abs_of_nonneg (by positivity), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    have ma : Measurable fun ξ => ENNReal.ofReal |Ψ₁ n ξ y| := (continuous_abs.measurable.comp (lin_meas fun i : Fin n => ⟪b i, G.u₁ y⟫)).ennreal_ofReal
    rw [lintegral_congr e1, lintegral_add_left ma]
    refine (add_le_add (a0 _ G.ub₁) (a0 _ G.ub₂)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.rpow_zero]; congr 1; ring
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ m N : ℕ, ∀ n, ((gn n).map (Φ n)) (KK E m N)ᶜ ≤ ε := fun ε hε => by
    set M := (1 + G.c₀ ^ 2) * (2 * G.C) * Iw E (G.q - 0) with hM
    have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Iw_nonneg _)
    have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (M / N)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat M)
    obtain ⟨N, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
    refine ⟨G.m, N, fun n => ?_⟩
    refine (tight_of_rep (Q := gn n) (hΦm n) (Ψ := fun ξ y => |Ψ₁ n ξ y| + |Ψ₂ n ξ y|) (DD := fun f y => |G.D₁ f y| + |G.D₂ f y|) (c := 2 * G.C) (B := 1 + G.c₀ ^ 2) (p := 0) (q := G.q)
      ?_ (by positivity) (by positivity) (by linarith) (hrep n) (fun f y => ?_) (hmom n) h3).trans h2
    · exact (continuous_abs.measurable.comp (m1 n)).add (continuous_abs.measurable.comp (m2 n))
    · rw [abs_of_nonneg (by positivity)]; linarith [G.Db₁ f y, G.Db₂ f y]
  obtain ⟨μ, hμ, -, hμc⟩ := weak_of_char htight dense_univ (c := fun f => Complex.exp (-((‖G.v f‖ ^ 2 : ℝ) : ℂ) / 2)) fun f _ => by
    have e1 : ∀ n, ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂((gn n).map (Φ n)) = Complex.exp (-((∑ i ∈ Finset.range n, ⟪b i, G.v f⟫ ^ 2 : ℝ) : ℂ) / 2) := fun n => by
      rw [integral_map (hΦm n).aemeasurable (cexp_cont f).aestronglyMeasurable]
      simp only [hΦv]
      rw [gn_char, Fin.sum_univ_eq_sum_range (fun i => ⟪b i, G.v f⟫ ^ 2) n]
    simp only [e1]
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.div_const (Tendsto.neg ?_) _)
    exact (Complex.continuous_ofReal.tendsto _).comp (hb (G.v f)).tendsto_sum_nat
  exact ⟨μ, hμ, fun f => hμc f (mem_univ f)⟩

end Minlos

end ConformalPhi4
