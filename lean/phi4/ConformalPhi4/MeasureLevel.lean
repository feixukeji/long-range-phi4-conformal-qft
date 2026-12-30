/-
从极限测度 `ν` 的性质到猜想 4 的公式（第 13.2 节）。

输入是第 4 稿对 `φ⁴` 模型得到的三件事（接口 `ScalingLimitData`）：
  * 逐点关联存在（命题 13.1）；
  * 平移、`O(d)`、伸缩不变（命题 10.3、推论 12.5）；
  * 特殊共形 Ward 恒等式的矩形式（定理 12.7，把 `f` 换成 `∑ tᵢ fᵢ` 取 `t₁⋯tₙ` 的系数）。
输出是 `GloballyConformal`。这一步不用 [2] 的任何估计。
-/
import ConformalPhi4.Statement

open MeasureTheory Filter Topology OnePoint Set
open scoped SchwartzMap ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 共轭共形作用 `(δ*_{ξ_b} f)(x) = -div(ξ_b f)(x) + 2Δ⟨b,x⟩ f(x)`，`div ξ_b = 2d⟨b,x⟩`。 -/
noncomputable def deltaStar (Δ : ℝ) (b : E) (f : E → ℝ) (x : E) : ℝ :=
  - fderiv ℝ f x (xi b x) + 2 * (Δ - Module.finrank ℝ E) * ⟪b, x⟫ * f x

/-- 极限测度的接口。 -/
structure ScalingLimitData (Δ : ℝ) (ν : Measure (Field E)) (S : ∀ n : ℕ, (Fin n → E) → ℝ) :
    Prop where
  corr : HasPointwiseCorrelations ν S
  inv : IsScaleInvariantField Δ ν
  /-- `∑ᵢ E_ν[φ(δ*_{ξ_b} fᵢ) ∏_{j≠i} φ(fⱼ)] = 0` -/
  ward : ∀ (b : E) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)), (∀ i, HasCompactSupport (f i)) →
    (∀ i x, g i x = deltaStar Δ b (f i) x) →
    ∑ i, ∫ φ : Field E, ∏ j, φ (Function.update f i (g i) j) ∂ν = 0

/-- 两个在 `U` 上连续的函数，若对一切支在 `U` 中的乘积型试验函数积分相同，则在 `U` 上相等。 -/
lemma eq_of_prodTest {ι : Type*} [Fintype ι] {T₁ T₂ : (ι → E) → ℝ} {U : Set (ι → E)}
    (hU : IsOpen U) (h₁ : ContinuousOn T₁ U) (h₂ : ContinuousOn T₂ U)
    (h : ∀ f : ι → E → ℝ, IsProdTest U f → ∫ x, prodFun f x * T₁ x = ∫ x, prodFun f x * T₂ x)
    {x : ι → E} (hx : x ∈ U) : T₁ x = T₂ x := by
  obtain ⟨f, hf, hlim⟩ := exists_approx (F := ℝ) hU hx
  exact tendsto_nhds_unique (hlim T₁ h₁) ((hlim T₂ h₂).congr fun n => (h _ (hf n)).symm)

/-- 试验函数化为 Schwartz 函数。 -/
noncomputable def IsProdTest.schwartz {ι : Type*} [Fintype ι] {U : Set (ι → E)} {f : ι → E → ℝ}
    (hf : IsProdTest U f) (i : ι) : 𝓢(E, ℝ) := (hf.compact i).toSchwartzMap (hf.smooth i)

@[simp] lemma IsProdTest.schwartz_apply {ι : Type*} [Fintype ι] {U : Set (ι → E)}
    {f : ι → E → ℝ} (hf : IsProdTest U f) (i : ι) (x : E) : hf.schwartz i x = f i x := rfl

lemma measurable_eval (f : 𝓢(E, ℝ)) : Measurable fun φ : Field E => φ f :=
  (WeakDual.eval_continuous f).measurable

/-- 有限维分布相同 ⟹ 矩相同。 -/
lemma moment_eq_of_law {ν : Measure (Field E)} {n : ℕ} {f g : Fin n → 𝓢(E, ℝ)}
    (h : ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))) :
    ∫ φ : Field E, ∏ i, φ (g i) ∂ν = ∫ φ : Field E, ∏ i, φ (f i) ∂ν := by
  have hm : ∀ k : Fin n → 𝓢(E, ℝ), AEMeasurable (fun (φ : Field E) i => φ (k i)) ν := fun k =>
    (measurable_pi_lambda _ fun i => measurable_eval (k i)).aemeasurable
  have hc : Continuous fun t : Fin n → ℝ => ∏ i, t i :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  have key : ∀ k : Fin n → 𝓢(E, ℝ), ∫ φ : Field E, ∏ i, φ (k i) ∂ν =
      ∫ t : Fin n → ℝ, ∏ i, t i ∂(ν.map fun (φ : Field E) i => φ (k i)) := fun k =>
    (integral_map (hm k) hc.aestronglyMeasurable).symm
  rw [key g, key f, h]

namespace ScalingLimitData

variable {Δ : ℝ} {ν : Measure (Field E)} {S : ∀ n : ℕ, (Fin n → E) → ℝ}

/-- 不变性转成 `S_n` 的积分等式。 -/
lemma integral_eq (h : HasPointwiseCorrelations ν S) {n : ℕ} {f g : Fin n → 𝓢(E, ℝ)}
    (hl : ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))) :
    ∫ x : Fin n → E, (∏ i, g i (x i)) * S n x = ∫ x : Fin n → E, (∏ i, f i (x i)) * S n x := by
  rw [← h.moment, ← h.moment, moment_eq_of_law hl]

theorem wardData (h : ScalingLimitData Δ ν S) (n : ℕ) : WardData Δ (S n) := by
  have hc := h.corr.cont n
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · -- 平移
    intro a x hx
    refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n fun i => x i + a) (T₂ := S n) ?_ hc ?_ hx
    · refine hc.comp (Continuous.continuousOn (by fun_prop)) fun y hy i j hij => hy ?_
      exact add_right_cancel hij
    · intro f hf
      have hg : IsProdTest univ fun i (t : E) => f i (t - a) :=
        ⟨fun i => (hf.smooth i).comp (contDiff_id.sub contDiff_const),
          fun i => (hf.compact i).comp_homeomorph (Homeomorph.subRight a), subset_univ _⟩
      have h1 := integral_eq h.corr
        (h.inv.transl a n hf.schwartz hg.schwartz fun i x => rfl)
      simp only [IsProdTest.schwartz_apply] at h1
      rw [show (∫ x, prodFun f x * S n x) = _ from h1.symm]
      rw [← integral_add_right_eq_self (fun x : Fin n → E => (∏ i, f i (x i - a)) * S n x)
        (fun _ => a)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [prodFun, Pi.add_apply, add_sub_cancel_right]
      rfl
  · -- 旋转与反射
    intro A x hx
    refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n fun i => A (x i)) (T₂ := S n) ?_ hc ?_ hx
    · refine hc.comp (Continuous.continuousOn ?_) fun y hy => A.injective.comp hy
      exact continuous_pi fun i => A.continuous.comp (continuous_apply i)
    · intro f hf
      have hg : IsProdTest univ fun i (t : E) => f i (A.symm t) :=
        ⟨fun i => (hf.smooth i).comp A.symm.contDiff,
          fun i => (hf.compact i).comp_homeomorph A.symm.toHomeomorph, subset_univ _⟩
      have h1 := integral_eq h.corr
        (h.inv.rot A.symm n hf.schwartz hg.schwartz fun i x => rfl)
      simp only [IsProdTest.schwartz_apply] at h1
      rw [show (∫ x, prodFun f x * S n x) = _ from h1.symm]
      have hmp : MeasurePreserving (fun x : Fin n → E => fun i => A (x i)) volume volume :=
        volume_preserving_pi fun _ => A.measurePreserving
      have hme : MeasurableEmbedding (fun x : Fin n → E => fun i => A (x i)) :=
        (Homeomorph.piCongrRight fun _ : Fin n => A.toHomeomorph).measurableEmbedding
      rw [← hmp.integral_comp hme fun x : Fin n → E => (∏ i, f i (A.symm (x i))) * S n x]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [prodFun]
  · -- 伸缩
    intro r hr x hx
    rw [Fintype.card_fin, smul_eq_mul]
    refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n fun i => r • x i)
      (T₂ := fun x => r ^ (-(n * Δ)) * S n x) ?_ (continuousOn_const.mul hc) ?_ hx
    · refine hc.comp (Continuous.continuousOn (by fun_prop)) fun y hy => ?_
      exact (smul_right_injective E hr.ne').comp hy
    · intro f hf
      set d := Module.finrank ℝ E with hd
      have hg : IsProdTest univ fun i (t : E) => r ^ (Δ - d) * f i (r⁻¹ • t) :=
        ⟨fun i => contDiff_const.mul ((hf.smooth i).comp (contDiff_id.const_smul r⁻¹)),
          fun i => ((hf.compact i).comp_homeomorph
            (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).mul_left, subset_univ _⟩
      have h1 := integral_eq h.corr
        (h.inv.scale r hr n hf.schwartz hg.schwartz fun i x => rfl)
      simp only [IsProdTest.schwartz_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, mul_assoc] at h1
      rw [integral_const_mul] at h1
      have h2 := Measure.integral_comp_smul (volume : Measure (Fin n → E))
        (fun x : Fin n → E => (∏ i, f i (r⁻¹ • x i)) * S n x) r
      have h3 : Module.finrank ℝ (Fin n → E) = n * d := by
        simp [Module.finrank_pi_fintype, hd]
      have h4 : (∫ x : Fin n → E, prodFun f x * S n fun i => r • x i) =
          ∫ x : Fin n → E, (∏ i, f i (r⁻¹ • (r • x) i)) * S n (r • x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [prodFun, Pi.smul_apply, inv_smul_smul₀ hr.ne']
        rfl
      have h5 : (∫ x, prodFun f x * (r ^ (-(n * Δ)) * S n x)) =
          r ^ (-(n * Δ)) * ∫ x, (∏ i, f i (x i)) * S n x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [prodFun]; ring
      rw [h4, h2, h5, ← h1, h3, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc]
      congr 1
      rw [← Real.rpow_natCast r (n * d), ← Real.rpow_neg hr.le, ← Real.rpow_natCast (r ^ (Δ - d)) n,
        ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      push_cast; ring
  · -- 特殊共形 Ward 恒等式
    intro b f hf
    classical
    have hdiff : ∀ i, Differentiable ℝ (f i) := fun i => (hf.smooth i).differentiable (by simp)
    have hxi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xi b) := by
      unfold xi
      exact (((contDiff_const.inner ℝ contDiff_id).const_smul (2 : ℝ)).smul contDiff_id).sub
        ((contDiff_norm_sq ℝ).smul contDiff_const)
    have hg : IsProdTest univ fun i => deltaStar Δ b (f i) := by
      refine ⟨fun i => ?_, fun i => ?_, subset_univ _⟩
      · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => fderiv ℝ (f i) x (xi b x) :=
          ((hf.smooth i).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply hxi
        have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E => ⟪b, x⟫ := contDiff_const.inner ℝ contDiff_id
        exact h1.neg.add ((contDiff_const.mul h2).mul (hf.smooth i))
      · refine HasCompactSupport.intro (hf.compact i) fun x hx => ?_
        have h1 : fderiv ℝ (f i) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h' => hx (tsupport_fderiv_subset ℝ h')
        simp [deltaStar, h1, image_eq_zero_of_notMem_tsupport hx]
    have h0 := h.ward b n hf.schwartz hg.schwartz (fun i => hf.compact i) (fun i x => rfl)
    simp only [h.corr.moment] at h0
    rw [← integral_finsetSum _ fun i _ => h.corr.integrable n _] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [← Finset.sum_mul]
    congr 1
    have h3 : ∀ i, (∏ j, (Function.update hf.schwartz i (hg.schwartz i) j) (x j)) =
        (∏ j ∈ Finset.univ.erase i, f j (x j)) * deltaStar Δ b (f i) (x i) := by
      intro i
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rfl
    simp only [h3]
    rw [fderiv_prodFun_apply fun i => (hdiff i (x i)).hasFDerivAt, ← Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : prodFun f x = (∏ j ∈ Finset.univ.erase i, f j (x j)) * f i (x i) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [h4, deltaStar]
    ring

/-- **接口 ⟹ 猜想 4**：极限测度有逐点关联、标度不变、满足特殊共形 Ward 恒等式，`d ≥ 2`，
则对一切 Möbius 变换协变。 -/
theorem globallyConformal (h : ScalingLimitData Δ ν S) (hd : 2 ≤ Module.finrank ℝ E) :
    GloballyConformal Δ S := by
  intro n f hf x y hx hy
  exact mobius_covariance hd (h.wardData n) hf hx hy

end ScalingLimitData

end ConformalPhi4
