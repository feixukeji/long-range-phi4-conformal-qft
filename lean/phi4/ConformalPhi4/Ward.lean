/-
特殊共形 Ward 恒等式（弱形式，乘积型试验函数）⟹ 反演协变。

思路：反演 `J` 把 `ξ_b(x) = 2⟨b,x⟩x - |x|² b` 拉直成常向量场 `-b`。所以
`T y = ∏ |y_i|^{-2Δ} S (J y)` 沿 `b` 方向的弱导数为零，由 `eq_of_weak_translation`
它沿不碰到原点的线段不变。再用恒等式 `J (J (x+e) - e) + e = R_e (J x)`，
加上 `S` 的平移、旋转不变性，得 `S x = ∏ |x_i|^{-2Δ} S (J x)`。
-/
import ConformalPhi4.Inversion
import ConformalPhi4.WeakTranslation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.GroupTheory.CosetCover

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 特殊共形 Killing 场 `ξ_b(x) = 2⟨b,x⟩x - |x|² b`。 -/
def xi (b x : E) : E := (2 * ⟪b, x⟫) • x - (‖x‖ ^ 2) • b

lemma inner_xi (b x : E) : ⟪x, xi b x⟫ = ⟪b, x⟫ * ‖x‖ ^ 2 := by
  rw [xi, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm b x]
  ring

/-- `J` 在 `x ≠ 0` 处的导数。 -/
noncomputable def dJ (x : E) : E →L[ℝ] E := (‖x‖ ^ 2)⁻¹ • ((refl x : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E)

lemma hasFDerivAt_J {x : E} (hx : x ≠ 0) : HasFDerivAt J (dJ x) x := by
  have h := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := 1) hx
  have h1 : (J : E → E) = EuclideanGeometry.inversion (0 : E) 1 := funext J_eq_inversion
  rw [h1]
  have h2 : dJ x = (1 / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : E →L[ℝ] E) := by
    rw [dist_zero_right, sub_zero, one_div, inv_pow]; rfl
  rw [h2]; exact h

/-- 反演把 `ξ_b` 拉直：`DJ(x) ξ_b(x) = -b`。 -/
lemma dJ_xi (b : E) {x : E} (hx : x ≠ 0) : dJ x (xi b x) = -b := by
  have hM : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have : dJ x (xi b x) = (‖x‖ ^ 2)⁻¹ • refl x (xi b x) := rfl
  rw [this, refl_apply, inner_xi, xi]
  match_scalars <;> field_simp <;> ring

section
variable [FiniteDimensional ℝ E]

/-- 等距的行列式为 `±1`。 -/
lemma abs_det_isometry (A : E ≃ₗᵢ[ℝ] E) : |LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
  set b := stdOrthonormalBasis ℝ E
  have h1 := b.det_to_matrix_orthonormalBasis (b.map A)
  have h2 : ⇑(b.map A) = (A.toLinearEquiv : E →ₗ[ℝ] E) ∘ b.toBasis := by
    ext i; simp
  rw [h2, Module.Basis.det_comp, Module.Basis.det_self, mul_one, Real.norm_eq_abs] at h1
  exact h1

lemma abs_det_dJ (x : E) : |(dJ x).det| = ((‖x‖ ^ 2)⁻¹) ^ Module.finrank ℝ E := by
  have h : (dJ x).det = ((‖x‖ ^ 2)⁻¹) ^ Module.finrank ℝ E *
      LinearMap.det ((refl x).toLinearEquiv : E →ₗ[ℝ] E) := by
    rw [dJ, ContinuousLinearMap.det]
    exact LinearMap.det_smul _ _
  rw [h, abs_mul, abs_det_isometry, mul_one, abs_of_nonneg (by positivity)]

end

variable {ι : Type*} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- 互异点构形空间。 -/
def Conf (ι E : Type*) : Set (ι → E) := {x | Function.Injective x}

/-- `S` 满足维数 `Δ` 的特殊共形 Ward 恒等式的弱形式。被积函数的系数是
`∑ᵢ (δ*_{ξ_b} f_i)(x_i) ∏_{j≠i} f_j(x_j)`，`δ*_ξ f = -div(ξ f) + 2Δ⟨b,x⟩ f`，`div ξ_b = 2d⟨b,x⟩`。 -/
def SpecialWard [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Δ : ℝ) (S : (ι → E) → F) : Prop :=
  ∀ (b : E) (f : ι → E → ℝ), IsProdTest (Conf ι E) f →
    ∫ x, (- fderiv ℝ (prodFun f) x (fun i => xi b (x i))
      + 2 * (Δ - Module.finrank ℝ E) * (∑ i, ⟪b, x i⟫) * prodFun f x) • S x = 0

/-- `|x|^{-2Δ}`，写成 `(|x|²)^{-Δ}`。 -/
noncomputable def wt (Δ : ℝ) (x : E) : ℝ := (‖x‖ ^ 2) ^ (-Δ)

lemma fderiv_prodFun_apply [DecidableEq ι] {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : ι → E}
    (hf : ∀ i, HasFDerivAt (f i) (f' i) (x i)) (v : ι → E) :
    fderiv ℝ (prodFun f) x v = ∑ i, (∏ j ∈ Finset.univ.erase i, f j (x j)) * f' i (v i) := by
  have h : ∀ i ∈ Finset.univ, HasFDerivAt (fun x : ι → E => f i (x i))
      ((f' i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i)) x :=
    fun i _ => (hf i).comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i).hasFDerivAt
  have h2 := HasFDerivAt.finsetProd h
  have h3 : fderiv ℝ (prodFun f) x = _ := h2.fderiv
  rw [h3]
  simp [ContinuousLinearMap.sum_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- 经反演变换的关联函数。 -/
noncomputable def twist (Δ : ℝ) (S : (ι → E) → F) (y : ι → E) : F :=
  (∏ i, wt Δ (y i)) • S (fun i => J (y i))

/-- `twist` 的定义域：互异且都不为零。 -/
def Conf₀ (ι E : Type*) [Zero E] : Set (ι → E) := {y | Function.Injective y ∧ ∀ i, y i ≠ 0}

lemma isOpen_conf : IsOpen (Conf ι E) := by
  have : Conf ι E = ⋂ (i : ι) (j : ι) (_ : i ≠ j), {x : ι → E | x i ≠ x j} := by
    ext x
    simp only [Conf, mem_ofPred_eq, mem_iInter, Function.Injective]
    exact ⟨fun h i j hij hx => hij (h hx), fun h i j hx => by_contra fun hij => h i j hij hx⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

lemma isOpen_conf₀ : IsOpen (Conf₀ ι E) := by
  have : Conf₀ ι E = Conf ι E ∩ ⋂ i, {x : ι → E | x i ≠ 0} := by
    ext x; simp [Conf₀, Conf]
  rw [this]
  exact isOpen_conf.inter (isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_apply i) continuous_const)

lemma continuousAt_J {x : E} (hx : x ≠ 0) : ContinuousAt (J : E → E) x :=
  (hasFDerivAt_J hx).continuousAt

lemma continuousOn_twist {Δ : ℝ} {S : (ι → E) → F} (hS : ContinuousOn S (Conf ι E)) :
    ContinuousOn (twist Δ S) (Conf₀ ι E) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt (ContinuousAt.smul ?_ ?_)
  · refine tendsto_finsetProd _ fun i _ => ?_
    have h : ‖y i‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hy.2 i))
    exact (((continuous_apply i).norm.pow 2).continuousAt.rpow_const (Or.inl h))
  · have h1 : ContinuousAt S (fun i => J (y i)) :=
      hS.continuousAt (isOpen_conf.mem_nhds (J_injective.comp hy.1))
    refine ContinuousAt.comp (f := fun y : ι → E => fun i => J (y i)) h1 ?_
    exact continuousAt_pi.2 fun i =>
      ContinuousAt.comp (f := fun y : ι → E => y i) (continuousAt_J (hy.2 i))
        (continuous_apply i).continuousAt

/-- 权 `(|x|²)^p` 沿 `ξ_b` 的导数是 `2p⟨b,x⟩` 倍自身。 -/
lemma hasFDerivAt_normSq_rpow (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun x : E => (‖x‖ ^ 2) ^ p)
      ((p * (‖x‖ ^ 2) ^ (p - 1)) • (2 • innerSL ℝ x)) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.2 hx)))

/-- 把试验函数 `h` 拉回：`f x = (|x|²)^p h (J x)`。 -/
noncomputable def pull (p : ℝ) (h : E → ℝ) (x : E) : ℝ := (‖x‖ ^ 2) ^ p * h (J x)

lemma hasFDerivAt_pull {p : ℝ} {h : E → ℝ} (hh : Differentiable ℝ h) {x : E} (hx : x ≠ 0) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (pull p h) L x ∧
      ∀ b, L (xi b x) = -((‖x‖ ^ 2) ^ p * fderiv ℝ h (J x) b) + 2 * p * ⟪b, x⟫ * pull p h x := by
  have h1 := hasFDerivAt_normSq_rpow p hx
  have h2 : HasFDerivAt (fun x => h (J x)) ((fderiv ℝ h (J x)).comp (dJ x)) x :=
    (hh (J x)).hasFDerivAt.comp x (hasFDerivAt_J hx)
  refine ⟨_, h1.mul h2, fun b => ?_⟩
  have hM : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
  have hp : (‖x‖ ^ 2) ^ (p - 1) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ p := by
    rw [← Real.rpow_add_one hM.ne', sub_add_cancel]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, dJ_xi b hx, map_neg, innerSL_apply_apply, inner_xi, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, pull]
  rw [← hp]
  ring

lemma contDiffAt_J {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (J : E → E) x := by
  have h : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv h).smul contDiffAt_id

/-- 拉回后仍是乘积型试验函数。 -/
lemma isProdTest_pull (p : ℝ) {h : ι → E → ℝ} (hh : IsProdTest (Conf₀ ι E) h)
    (h0 : ∀ i, (0 : E) ∉ tsupport (h i)) :
    IsProdTest (Conf ι E) (fun i => pull p (h i)) ∧
      ∀ i, (0 : E) ∉ tsupport (pull p (h i)) := by
  have hKc : ∀ i, IsCompact (J '' tsupport (h i)) := fun i =>
    (hh.compact i).image_of_continuousOn fun x hx =>
      (continuousAt_J (fun hx0 => h0 i (hx0 ▸ hx))).continuousWithinAt
  have hK0 : ∀ i, (0 : E) ∉ J '' tsupport (h i) := by
    rintro i ⟨x, hx, hx0⟩
    exact h0 i ((J_eq_zero.1 hx0) ▸ hx)
  have hz : ∀ i x, x ∉ J '' tsupport (h i) → pull p (h i) x = 0 := by
    intro i x hx
    have : J x ∉ tsupport (h i) := fun hJ => hx ⟨J x, hJ, J_J x⟩
    simp [pull, image_eq_zero_of_notMem_tsupport this]
  have hts : ∀ i, tsupport (pull p (h i)) ⊆ J '' tsupport (h i) := fun i =>
    closure_minimal (fun x hx => by_contra fun hx' => hx (hz i x hx')) (hKc i).isClosed
  refine ⟨⟨fun i => ?_, fun i => (hKc i).of_isClosed_subset (isClosed_tsupport _) (hts i), ?_⟩,
    fun i hi => hK0 i (hts i hi)⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ J '' tsupport (h i)
    · have hx0 : x ≠ 0 := fun hx0 => hK0 i (hx0 ▸ hx)
      have hM : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx0)
      exact ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne hM).mul
        ((hh.smooth i).contDiffAt.comp x (contDiffAt_J hx0))
    · have : pull p (h i) =ᶠ[𝓝 x] fun _ => 0 :=
        eventually_of_mem ((hKc i).isClosed.isOpen_compl.mem_nhds hx) fun y hy => hz i y hy
      exact contDiffAt_const.congr_of_eventuallyEq this
  · intro x hx a a' haa
    have h1 : (fun i => J (x i)) ∈ Conf₀ ι E := by
      refine hh.support fun i _ => ?_
      obtain ⟨y, hy, hyx⟩ := hts i (hx i (mem_univ i))
      show J (x i) ∈ _
      rwa [← hyx, J_J]
    exact h1.1 (show J (x a) = J (x a') by rw [haa])

/-- `twist` 沿对角平移方向 `(b,…,b)` 的弱导数为零。 -/
theorem weak_twist {Δ : ℝ} {S : (ι → E) → F} (hW : SpecialWard Δ S) (b : E)
    (h : ι → E → ℝ) (hh : IsProdTest (Conf₀ ι E) h) :
    ∫ y, (fderiv ℝ (prodFun h) y fun _ => b) • twist Δ S y = 0 := by
  classical
  by_cases hne : ∀ i, (tsupport (h i)).Nonempty
  swap
  · -- 某个因子恒为零
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have : prodFun h = fun _ => 0 := by
      ext y
      exact prodFun_eq_zero fun hy => by simpa [hi] using hy i (mem_univ i)
    simp [this]
  have h0 : ∀ i, (0 : E) ∉ tsupport (h i) := by
    intro i hi
    choose y hy using hne
    have : Function.update y i 0 ∈ Conf₀ ι E := by
      refine hh.support fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simpa [hj] using hy j
    exact this.2 i (by simp)
  set d := Module.finrank ℝ E with hd
  set p : ℝ := Δ - d with hp
  obtain ⟨hf, hf0⟩ := isProdTest_pull p hh h0
  set f : ι → E → ℝ := fun i => pull p (h i) with hfdef
  have hWf := hW b f hf
  set A : Set (ι → E) := {y | ∀ i, y i ≠ 0} with hA
  have hAo : IsOpen A := by
    have : A = ⋂ i, {x : ι → E | x i ≠ 0} := by ext x; simp [hA]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  let Φ : (ι → E) → (ι → E) := fun y i => J (y i)
  have hΦA : Φ '' A = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i; exact J_ne_zero (hy i)
    · intro hx; exact ⟨Φ x, fun i => J_ne_zero (hx i), funext fun i => J_J _⟩
  have hΦi : InjOn Φ A := fun x _ y _ hxy => funext fun i => J_injective (congrFun hxy i)
  let Φ' : (ι → E) → ((ι → E) →L[ℝ] (ι → E)) := fun y =>
    ContinuousLinearMap.pi fun i => (dJ (y i)).comp (ContinuousLinearMap.proj i)
  have hΦ' : ∀ y ∈ A, HasFDerivWithinAt Φ (Φ' y) A y := by
    intro y hy
    refine HasFDerivAt.hasFDerivWithinAt (hasFDerivAt_pi.2 fun i => ?_)
    exact (hasFDerivAt_J (hy i)).comp y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i).hasFDerivAt
  have hdet : ∀ y, |(Φ' y).det| = ∏ i, ((‖y i‖ ^ 2)⁻¹) ^ d := by
    intro y
    rw [show (Φ' y).det = ∏ i, (dJ (y i)).det from ContinuousLinearMap.det_pi _, Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ => abs_det_dJ (y i)
  -- 两边的被积函数在 `A` 外为零
  have hout : ∀ g : ι → E → ℝ, (∀ i, (0 : E) ∉ tsupport (g i)) → ∀ x ∉ A,
      prodFun g x = 0 ∧ fderiv ℝ (prodFun g) x = 0 := by
    intro g hg x hx
    simp only [hA, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨i, hi⟩ := hx
    have hx' : x ∉ tsupport (prodFun g) := fun hmem =>
      hg i (hi ▸ tsupport_prodFun_subset g hmem i (mem_univ i))
    exact ⟨image_eq_zero_of_notMem_tsupport hx',
      image_eq_zero_of_notMem_tsupport fun hmem => hx' (tsupport_fderiv_subset ℝ hmem)⟩
  -- 逐点恒等式
  have hpt : ∀ y ∈ A, |(Φ' y).det| * (- fderiv ℝ (prodFun f) (Φ y) (fun i => xi b (Φ y i))
      + 2 * (Δ - d) * (∑ i, ⟪b, Φ y i⟫) * prodFun f (Φ y))
      = (∏ i, wt Δ (y i)) * fderiv ℝ (prodFun h) y (fun _ => b) := by
    intro y hy
    have hx : ∀ i, Φ y i ≠ 0 := fun i => J_ne_zero (hy i)
    choose L hL hLb using fun i =>
      hasFDerivAt_pull (p := p) ((hh.smooth i).differentiable (by simp)) (hx i)
    rw [fderiv_prodFun_apply hL,
      fderiv_prodFun_apply fun i => ((hh.smooth i).differentiable (by simp) (y i)).hasFDerivAt]
    have hJJ : ∀ i, J (Φ y i) = y i := fun i => J_J _
    have hfi : ∀ i, f i (Φ y i) = (‖Φ y i‖ ^ 2) ^ p * h i (y i) := fun i => by
      simp only [hfdef, pull, hJJ]
    have e1 : ∀ i, (∏ j ∈ Finset.univ.erase i, f j (Φ y j)) * L i (xi b (Φ y i))
        = -((∏ j, (‖Φ y j‖ ^ 2) ^ p) *
            ((∏ j ∈ Finset.univ.erase i, h j (y j)) * fderiv ℝ (h i) (y i) b))
          + 2 * p * ⟪b, Φ y i⟫ * prodFun f (Φ y) := by
      intro i
      have h1 : prodFun f (Φ y) = (∏ j ∈ Finset.univ.erase i, f j (Φ y j)) * f i (Φ y i) :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      have h2 : (∏ j, (‖Φ y j‖ ^ 2) ^ p) =
          (∏ j ∈ Finset.univ.erase i, (‖Φ y j‖ ^ 2) ^ p) * (‖Φ y i‖ ^ 2) ^ p :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      have h3 : (∏ j ∈ Finset.univ.erase i, f j (Φ y j)) =
          (∏ j ∈ Finset.univ.erase i, (‖Φ y j‖ ^ 2) ^ p) *
            ∏ j ∈ Finset.univ.erase i, h j (y j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => hfi j
      have h4 : L i (xi b (Φ y i)) = _ := hLb i b
      rw [h4, h1, h2, hJJ, h3]
      show _ * (_ + 2 * p * ⟪b, Φ y i⟫ * f i (Φ y i)) = _
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hdet]
    have e2 : (∏ i, ((‖y i‖ ^ 2)⁻¹) ^ d) * (∏ j, (‖Φ y j‖ ^ 2) ^ p) = ∏ i, wt Δ (y i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have ht : (0 : ℝ) < ‖y i‖ ^ 2 := by have := hy i; positivity
      have h5 : ‖Φ y i‖ ^ 2 = (‖y i‖ ^ 2)⁻¹ := by
        show ‖J (y i)‖ ^ 2 = _
        rw [norm_J, inv_pow]
      rw [h5, ← Real.rpow_natCast, ← Real.rpow_add (inv_pos.2 ht), wt, Real.inv_rpow ht.le,
        ← Real.rpow_neg ht.le]
      congr 1
      rw [hp]; ring
    rw [← e2]
    ring
  -- 换元
  have step1 : ∫ x in A, (- fderiv ℝ (prodFun f) x (fun i => xi b (x i))
      + 2 * (Δ - d) * (∑ i, ⟪b, x i⟫) * prodFun f x) • S x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hWf
    · intro x hx
      obtain ⟨h1, h2⟩ := hout f hf0 x hx
      simp [h1, h2]
  rw [← hΦA, integral_image_eq_integral_abs_det_fderiv_smul volume hAo.measurableSet hΦ' hΦi]
    at step1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A), ← step1]
  · refine setIntegral_congr_fun hAo.measurableSet fun y hy => ?_
    simp only [smul_smul]
    rw [hpt y hy, twist, smul_smul, mul_comm]
  · intro y hy
    simp [(hout h h0 y hy).2]

/-- 单位向量，避开有限条直线（`d ≥ 2`）。 -/
lemma exists_unit_avoiding (hd : 2 ≤ Module.finrank ℝ E) (x : ι → E) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ i, e ∉ Submodule.span ℝ {x i} := by
  classical
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h1 : (⊤ : Submodule ℝ E) ∉
      insert ⊥ (Finset.univ.image fun i => Submodule.span ℝ {x i}) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨top_ne_bot, fun i hi => ?_⟩
    have h2 : Module.finrank ℝ (Submodule.span ℝ {x i}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({x i} : Set E)
    rw [hi, finrank_top] at h2
    omega
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem h1)
  simp only [mem_iUnion, not_exists] at hu
  have hu0 : u ≠ 0 := fun h => hu ⊥ (Finset.mem_insert_self _ _) (by simp [h])
  have hui : ∀ i, u ∉ Submodule.span ℝ {x i} := fun i =>
    hu _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu0], fun i hi => hui i ?_⟩
  have := Submodule.smul_mem _ ‖u‖ hi
  rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0), one_smul] at this

/-- **反演协变**。`S` 在互异点构形上连续，平移、旋转不变，满足特殊共形 Ward 恒等式，`d ≥ 2`；
则 `S x = ∏ |x_i|^{-2Δ} S (J x)`。 -/
theorem inversion_covariance (hd : 2 ≤ Module.finrank ℝ E) {Δ : ℝ} {S : (ι → E) → F}
    (hS : ContinuousOn S (Conf ι E))
    (htr : ∀ (a : E), ∀ x ∈ Conf ι E, S (fun i => x i + a) = S x)
    (hrot : ∀ (A : E ≃ₗᵢ[ℝ] E), ∀ x ∈ Conf ι E, S (fun i => A (x i)) = S x)
    (hW : SpecialWard Δ S) {x : ι → E} (hx : x ∈ Conf ι E) (hx0 : ∀ i, x i ≠ 0) :
    S x = (∏ i, wt Δ (x i)) • S (fun i => J (x i)) := by
  obtain ⟨e, he, hav⟩ := exists_unit_avoiding hd x
  have hy0 : ∀ i, x i + e ≠ 0 := fun i h => hav i <| by
    rw [Submodule.mem_span_singleton]
    exact ⟨-1, by simpa using (neg_eq_of_add_eq_zero_right h)⟩
  set y : ι → E := fun i => J (x i + e) with hy
  have hyc : y ∈ Conf₀ ι E :=
    ⟨fun i j hij => hx (add_right_cancel (J_injective hij)), fun i => J_ne_zero (hy0 i)⟩
  -- 线段 `y - s e` 不碰到原点
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (fun _ : ι => -e) ∈ Conf₀ ι E := by
    intro s hs
    refine ⟨fun i j hij => hyc.1 (by simpa using hij), fun i hi => ?_⟩
    have h1 : J (x i + e) = s • e := by
      simpa [hy, add_neg_eq_zero, sub_eq_zero] using hi
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact J_ne_zero (hy0 i) (by simpa using h1)
    have h2 : x i + e = s⁻¹ • e := by
      rw [← J_J (x i + e), h1, J_smul]
      simp [J, he]
    have h3 : x i = (s⁻¹ - 1) • e := by rw [sub_smul, one_smul, ← h2]; simp
    have h4 : s⁻¹ - 1 ≠ 0 := fun h => hx0 i (by rw [h3, h, zero_smul])
    refine hav i ?_
    rw [Submodule.mem_span_singleton]
    exact ⟨(s⁻¹ - 1)⁻¹, by rw [h3, smul_smul, inv_mul_cancel₀ h4, one_smul]⟩
  have key := eq_of_weak_translation isOpen_conf₀ (continuousOn_twist (Δ := Δ) hS)
    (fun _ : ι => -e) (fun h hh => weak_twist hW (-e) h hh) y hseg
  -- 两端的取值
  have hR : twist Δ S y = (∏ i, wt Δ (y i)) • S x := by
    rw [twist, ← htr e x hx]
    congr 2; ext i; simp [hy]
  have hxJ : (fun i => J (x i)) ∈ Conf ι E := J_injective.comp hx
  have hLv : twist Δ S (y + fun _ : ι => -e) =
      (∏ i, wt Δ (y i + -e)) • S (fun i => J (x i)) := by
    have h1 : ∀ i, J (y i + -e) + e = refl e (J (x i)) := fun i => by
      rw [← sub_eq_add_neg]; exact J_conj_translation _ _ he (hx0 i) (hy0 i)
    have hinj : (fun i => J (y i + -e)) ∈ Conf ι E := by
      intro i j hij
      have := congrArg (· + e) hij
      simp only [h1] at this
      exact hxJ ((refl e).injective this)
    rw [twist]
    congr 1
    calc S (fun i => J ((y + fun _ : ι => -e) i)) = S (fun i => J (y i + -e)) := rfl
      _ = S (fun i => J (y i + -e) + e) := (htr e _ hinj).symm
      _ = S (fun i => refl e (J (x i))) := by simp only [h1]
      _ = S (fun i => J (x i)) := hrot (refl e) _ hxJ
  rw [hR, hLv] at key
  have hprod : ∀ i, wt Δ (y i + -e) = wt Δ (y i) * wt Δ (x i) := by
    intro i
    have h1 : ‖y i + -e‖ ^ 2 = ‖y i‖ ^ 2 * ‖x i‖ ^ 2 := by
      rw [← sub_eq_add_neg, norm_J_add_sub _ _ he (hy0 i)]
      show _ = ‖J (x i + e)‖ ^ 2 * _
      rw [norm_J]; ring
    rw [wt, wt, wt, h1, Real.mul_rpow (by positivity) (by positivity)]
  have hpos : (∏ i, wt Δ (y i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have := hyc.2 i
    unfold wt; positivity
  rw [Finset.prod_congr rfl fun i _ => hprod i, Finset.prod_mul_distrib, mul_smul] at key
  exact (smul_right_injective F hpos key).symm

end ConformalPhi4
