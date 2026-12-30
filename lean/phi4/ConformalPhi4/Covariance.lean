/-
定理 6.4 / 定理 A 第 3 条、定理 D 第 4 条的共同部分：
平移、旋转、伸缩不变性加特殊共形 Ward 恒等式 ⟹ 对一切 Möbius 变换协变（`d ≥ 2`）。
本文件不依赖 Brydges–Mitter–Scoppola 的任何估计。
-/
import ConformalPhi4.Mobius
import ConformalPhi4.Ward

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open OnePoint

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `f` 在有限点附近的表示（在 `∞` 处取约定值 `0`）。 -/
noncomputable def finPart (f : Equiv.Perm (OnePoint E)) (x : E) : E := (f x).elim 0 id

/-- Jacobi 行列式的绝对值 `|J_f(x)|`。 -/
noncomputable def absJac (f : Equiv.Perm (OnePoint E)) (x : E) : ℝ :=
  |(fderiv ℝ (finPart f) x).det|

lemma abs_det_smul_isometry {r : ℝ} (hr : 0 < r) (A : E ≃ₗᵢ[ℝ] E) :
    |(r • (A : E →L[ℝ] E)).det| = r ^ Module.finrank ℝ E := by
  have h : (r • (A : E →L[ℝ] E)).det = r ^ Module.finrank ℝ E *
      LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E) := by
    rw [ContinuousLinearMap.det]; exact LinearMap.det_smul _ _
  rw [h, abs_mul, abs_det_isometry, mul_one, abs_of_nonneg (by positivity)]

lemma absJac_sim {f : Equiv.Perm (OnePoint E)} {r : ℝ} (hr : 0 < r) {A : E ≃ₗᵢ[ℝ] E} {a : E}
    (h : ∀ x : E, f x = ((r • A x + a : E) : OnePoint E)) (x : E) :
    absJac f x = r ^ Module.finrank ℝ E := by
  have h1 : finPart f = fun x => (r • (A : E →L[ℝ] E)) x + a := by
    ext x; simp [finPart, h]
  rw [absJac, h1, fderiv_add_const, ContinuousLinearMap.fderiv, abs_det_smul_isometry hr]

lemma absJac_inv {f : Equiv.Perm (OnePoint E)} {r : ℝ} (hr : 0 < r) {A : E ≃ₗᵢ[ℝ] E} {a p : E}
    (h : ∀ x : E, x ≠ p → f x = ((r • A (J (x - p)) + a : E) : OnePoint E)) {x : E} (hx : x ≠ p) :
    absJac f x = (r * (‖x - p‖ ^ 2)⁻¹) ^ Module.finrank ℝ E := by
  have h1 : finPart f =ᶠ[𝓝 x] fun x => (r • (A : E →L[ℝ] E)) (J (x - p)) + a := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [finPart, h y hy]
  have hx' : x - p ≠ 0 := sub_ne_zero.2 hx
  have h2 : HasFDerivAt (fun x => (r • (A : E →L[ℝ] E)) (J (x - p)) + a)
      ((r • (A : E →L[ℝ] E)).comp (dJ (x - p))) x := by
    have h3 : HasFDerivAt (fun x => J (x - p)) (dJ (x - p)) x := by
      have h5 := (hasFDerivAt_J hx').comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)
      rw [ContinuousLinearMap.comp_id] at h5
      exact h5
    exact ((r • (A : E →L[ℝ] E)).hasFDerivAt.comp x h3).add_const a
  rw [absJac, h1.fderiv_eq, h2.fderiv]
  have h4 : ((r • (A : E →L[ℝ] E)).comp (dJ (x - p))).det =
      (r • (A : E →L[ℝ] E)).det * (dJ (x - p)).det := LinearMap.det_comp _ _
  rw [h4, abs_mul, abs_det_smul_isometry hr, abs_det_dJ, mul_pow]

variable [MeasurableSpace E] [BorelSpace E]

/-- `n` 点函数的假设：连续，平移、`O(d)` 不变，伸缩协变，满足特殊共形 Ward 恒等式。
第 4 稿中：费米模型由定理 5.3、6.2 给出；`φ⁴` 由命题 10.3、推论 12.5、定理 12.7、命题 13.1 给出。 -/
structure WardData (Δ : ℝ) (S : (ι → E) → F) : Prop where
  cont : ContinuousOn S (Conf ι E)
  transl : ∀ (a : E), ∀ x ∈ Conf ι E, S (fun i => x i + a) = S x
  rot : ∀ (A : E ≃ₗᵢ[ℝ] E), ∀ x ∈ Conf ι E, S (fun i => A (x i)) = S x
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ Conf ι E,
    S (fun i => r • x i) = (r ^ (-(Fintype.card ι * Δ))) • S x
  special : SpecialWard Δ S

/-- **Möbius 协变**（定理 6.4）。对 `d ≥ 2`、一切 Möbius 变换 `f` 与互异且 `f(x_i) ≠ ∞` 的点，
`S(x) = ∏ |J_f(x_i)|^{Δ/d} S(f(x))`。 -/
theorem mobius_covariance (hd : 2 ≤ Module.finrank ℝ E) {Δ : ℝ} {S : (ι → E) → F}
    (hS : WardData Δ S) {f : Equiv.Perm (OnePoint E)} (hf : f ∈ Mobius E)
    {x y : ι → E} (hx : Function.Injective x) (hy : ∀ i, f (x i) = (y i : OnePoint E)) :
    S x = (∏ i, absJac f (x i) ^ (Δ / Module.finrank ℝ E)) • S y := by
  have hd0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : 0 < Module.finrank ℝ E := by omega
    exact_mod_cast this.ne'
  have hpow : ∀ t : ℝ, 0 ≤ t → (t ^ Module.finrank ℝ E) ^ (Δ / Module.finrank ℝ E) = t ^ Δ := by
    intro t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1; field_simp
  -- 相似变换的协变性
  have hsim : ∀ (r : ℝ) (_ : 0 < r) (A : E ≃ₗᵢ[ℝ] E) (a : E), ∀ z ∈ Conf ι E,
      S z = (r ^ Δ) ^ Fintype.card ι • S (fun i => r • A (z i) + a) := by
    intro r hr A a z hz
    have hz1 : (fun i => A (z i)) ∈ Conf ι E := A.injective.comp hz
    have hz2 : (fun i => r • A (z i)) ∈ Conf ι E :=
      (smul_right_injective E hr.ne').comp hz1
    rw [hS.transl a _ hz2, hS.scale r hr _ hz1, hS.rot A z hz, smul_smul, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    have : Δ * (Fintype.card ι : ℝ) + -(Fintype.card ι * Δ) = 0 := by ring
    rw [this, Real.rpow_zero, one_smul]
  cases Mobius.normalForm hf with
  | sim r hr A a hinf h =>
    have hyx : y = fun i => r • A (x i) + a := by
      ext i; exact OnePoint.coe_injective ((hy i).symm.trans (h (x i)))
    rw [hyx, hsim r hr A a x hx]
    congr 1
    simp only [absJac_sim hr h, hpow r hr.le, Finset.prod_const, Finset.card_univ]
  | inv r hr A a p hinf hp h =>
    have hxp : ∀ i, x i ≠ p := by
      intro i hi
      have := hy i
      rw [hi, hp] at this
      exact OnePoint.infty_ne_coe _ this
    have hyx : y = fun i => r • A (J (x i - p)) + a := by
      ext i; exact OnePoint.coe_injective ((hy i).symm.trans (h (x i) (hxp i)))
    have hz : (fun i => x i - p) ∈ Conf ι E := fun i j hij => hx (sub_left_injective hij)
    have hz0 : ∀ i, x i - p ≠ 0 := fun i => sub_ne_zero.2 (hxp i)
    have hzJ : (fun i => J (x i - p)) ∈ Conf ι E := J_injective.comp hz
    have h1 : S x = S (fun i => x i - p) := by
      rw [← hS.transl (-p) x hx]; simp only [sub_eq_add_neg]
    rw [h1, inversion_covariance hd hS.cont hS.transl hS.rot hS.special hz hz0,
      hsim r hr A a _ hzJ, smul_smul, hyx]
    congr 1
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have ht : (0 : ℝ) < ‖x i - p‖ ^ 2 := by have := hz0 i; positivity
    rw [absJac_inv hr h (hxp i), hpow _ (by positivity), Real.mul_rpow hr.le (by positivity),
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, wt, mul_comm]

end ConformalPhi4
