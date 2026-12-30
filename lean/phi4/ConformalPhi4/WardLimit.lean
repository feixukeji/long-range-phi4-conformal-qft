/-
第 12.4 节的极限论证（L2 层）。

  * `ward_of_decay`：恒等式 (12.1)、插入 `𝒪` 的衰减界、`C_ξ → 0`、`I_ξ → 0` 推出
    `E_ν[φ(δ*_ξ f) e^{φ(f)}] = 0`（定理 12.7 的最后一步）。
  * `ExpWard.moment`：指数形式的 Ward 恒等式推出矩形式（第 13.2 节“取 `t₁⋯tₙ` 的系数”）。
    证明不用极化恒等式：逐次沿 `f + s h` 在 `s = 0` 处求导。
-/
import ConformalPhi4.MeasureLevel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Filter Topology Set
open scoped SchwartzMap ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

/-! ### 由衰减得到 Ward 恒等式 -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 定理 12.7 的最后一步。`σ` 至多线性增长；`T N m x` 是 `Λ³ E^T[e^{φ(f)}; 𝒪(Λx)]`，以
`C q^N (1+|x|)^{-p}` 为界，`p > d + 1`（文中 `d = 3`，`p = 3 + 2Δ - 3η₀ > 4`）；
`W N m` 是 (12.1) 的左边。先 `m → ∞` 再 `N → ∞`。 -/
theorem ward_of_decay (μ : Measure E) [μ.IsAddHaarMeasure] {σ : E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hσ : ∀ x, |σ x| ≤ B * (1 + ‖x‖)) {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) + 1 < p)
    {T : ℕ → ℕ → E → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT : ∀ N m x, |T N m x| ≤ C * q ^ N * (1 + ‖x‖) ^ (-p))
    {Cx Ix W : ℕ → ℕ → ℝ} (hid : ∀ N m, W N m = ∫ x, σ x * T N m x ∂μ + Cx N m + Ix N m)
    (hCx : ∀ η > 0, ∃ N₀, ∀ N ≥ N₀, ∀ m, |Cx N m| ≤ η)
    (hIx : ∀ η > 0, ∃ m₀, ∀ m ≥ m₀, ∀ N, |Ix N m| ≤ η)
    {W' : ℕ → ℝ} {w : ℝ} (hW : ∀ N, Tendsto (W N) atTop (𝓝 (W' N)))
    (hW' : Tendsto W' atTop (𝓝 w)) : w = 0 := by
  set K : ℝ := ∫ x : E, (1 + ‖x‖) ^ (-(p - 1)) ∂μ with hK
  have hint : Integrable (fun x : E => (1 + ‖x‖) ^ (-(p - 1))) μ :=
    integrable_one_add_norm (by linarith)
  have hK0 : 0 ≤ K := integral_nonneg fun x => by positivity
  -- 积分项的界
  have hJ : ∀ N m, |∫ x, σ x * T N m x ∂μ| ≤ B * C * K * q ^ N := by
    intro N m
    have h1 : ∀ x, ‖σ x * T N m x‖ ≤ B * C * q ^ N * (1 + ‖x‖) ^ (-(p - 1)) := by
      intro x
      have h0 : (0 : ℝ) < 1 + ‖x‖ := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |σ x| * |T N m x| ≤ (B * (1 + ‖x‖)) * (C * q ^ N * (1 + ‖x‖) ^ (-p)) :=
            mul_le_mul (hσ x) (hT N m x) (abs_nonneg _) (by positivity)
        _ = B * C * q ^ N * ((1 + ‖x‖) ^ (-p) * (1 + ‖x‖)) := by ring
        _ = _ := by
            rw [← Real.rpow_add_one h0.ne']; congr 2; ring
    calc |∫ x, σ x * T N m x ∂μ| ≤ ∫ x, B * C * q ^ N * (1 + ‖x‖) ^ (-(p - 1)) ∂μ :=
          norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall h1)
      _ = _ := by rw [integral_const_mul]; ring
  have hqN : Tendsto (fun N : ℕ => B * C * K * q ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (B * C * K)
  have habs : ∀ η > 0, |w| ≤ 3 * η := by
    intro η hη
    obtain ⟨N₀, hN₀⟩ := hCx η hη
    obtain ⟨m₀, hm₀⟩ := hIx η hη
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hqN.eventually_le_const hη)
    have hWN : ∀ N ≥ max N₀ N₁, |W' N| ≤ 3 * η := by
      intro N hN
      refine le_of_tendsto (hW N).abs (eventually_atTop.2 ⟨m₀, fun m hm => ?_⟩)
      rw [hid]
      have h1 := (hJ N m).trans (hN₁ N (le_trans (le_max_right _ _) hN))
      have h2 := hN₀ N (le_trans (le_max_left _ _) hN) m
      have h3 := hm₀ m hm N
      have h4 := (abs_add_le (∫ x, σ x * T N m x ∂μ + Cx N m) (Ix N m)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    exact le_of_tendsto hW'.abs (eventually_atTop.2 ⟨_, hWN⟩)
  have : |w| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := habs (η / 3) (by positivity)
    linarith
  exact abs_nonpos_iff.1 this

end Decay

/-! ### 指数形式 ⟹ 矩形式 -/

namespace ExpWard

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `Y` 乘任何 `e^{X f}` 都可积。 -/
def Good (ν : Measure Ω) (X : V →ₗ[ℝ] (Ω → ℝ)) (Y : Ω → ℝ) : Prop :=
  ∀ f : V, Integrable (fun o => Y o * Real.exp (X f o)) ν

variable {X : V →ₗ[ℝ] (Ω → ℝ)}

lemma abs_le_exp_add_exp (t : ℝ) : |t| ≤ Real.exp t + Real.exp (-t) := by
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
  · linarith [Real.add_one_le_exp (-t), Real.exp_pos t]

lemma exp_smul_le {s t : ℝ} (hs : |s| ≤ 1) : Real.exp (s * t) ≤ Real.exp t + Real.exp (-t) := by
  have h : s * t ≤ |t| := by
    calc s * t ≤ |s * t| := le_abs_self _
      _ = |s| * |t| := abs_mul _ _
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |t| := one_mul _
  refine (Real.exp_le_exp.2 h).trans ?_
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-t)]
  · linarith [Real.exp_pos t]

lemma Good.aesm {Y : Ω → ℝ} (hY : Good ν X Y) : AEStronglyMeasurable Y ν := by
  have := (hY 0).aestronglyMeasurable
  simpa using this

lemma Good.mul (hX : ∀ f, AEStronglyMeasurable (X f) ν) {Y : Ω → ℝ} (hY : Good ν X Y) (h : V) :
    Good ν X (fun o => Y o * X h o) := by
  intro f
  have h1 := ((hY (f + h)).norm.add (hY (f - h)).norm)
  refine h1.mono' ?_ (Eventually.of_forall fun o => ?_)
  · exact (hY.aesm.mul (hX h)).mul (Real.continuous_exp.comp_aestronglyMeasurable (hX f))
  · simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, map_add, map_sub, Pi.sub_apply,
      Real.abs_exp]
    have h2 := abs_le_exp_add_exp (X h o)
    have h3 : Real.exp (X f o + X h o) + Real.exp (X f o - X h o) =
        Real.exp (X f o) * (Real.exp (X h o) + Real.exp (-(X h o))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    calc |Y o| * |X h o| * Real.exp (X f o)
        ≤ |Y o| * (Real.exp (X h o) + Real.exp (-(X h o))) * Real.exp (X f o) := by gcongr
      _ = |Y o| * (Real.exp (X f o + X h o) + Real.exp (X f o - X h o)) := by rw [h3]; ring
      _ = _ := by ring

lemma Good.add {Y Z : Ω → ℝ} (hY : Good ν X Y) (hZ : Good ν X Z) :
    Good ν X (fun o => Y o + Z o) := fun f => by
  have h := (hY f).add (hZ f)
  refine h.congr (Eventually.of_forall fun o => ?_)
  simp only [Pi.add_apply, add_mul]

/-- 沿 `f + s h` 求导。 -/
lemma Good.hasDerivAt (hX : ∀ f, AEStronglyMeasurable (X f) ν) {Y : Ω → ℝ} (hY : Good ν X Y)
    (f h : V) : HasDerivAt (fun s : ℝ => ∫ o, Y o * Real.exp (X (f + s • h) o) ∂ν)
      (∫ o, Y o * X h o * Real.exp (X f o) ∂ν) 0 := by
  have hYh := hY.mul hX h
  have hb : Integrable (fun o => ‖Y o * X h o * Real.exp (X (f + h) o)‖ +
      ‖Y o * X h o * Real.exp (X (f - h) o)‖) ν := (hYh (f + h)).norm.add (hYh (f - h)).norm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℝ)
    (F := fun (s : ℝ) o => Y o * Real.exp (X (f + s • h) o))
    (F' := fun (s : ℝ) o => Y o * X h o * Real.exp (X (f + s • h) o))
    (x₀ := (0 : ℝ)) (s := Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s => (hY (f + s • h)).aestronglyMeasurable)
    (hY _) (hYh _).aestronglyMeasurable
    (Eventually.of_forall fun o s hs => ?_) hb (Eventually.of_forall fun o s _ => ?_)
  · simpa using key.2
  · have hs' : |s| ≤ 1 := by
      have := mem_ball_zero_iff.1 hs
      exact (Real.norm_eq_abs s ▸ this).le
    simp only [norm_mul, Real.norm_eq_abs, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Real.abs_exp, Real.exp_add]
    have h1 := exp_smul_le (t := X h o) hs'
    have h2 : Real.exp (X f o - X h o) = Real.exp (X f o) * Real.exp (-(X h o)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [h2]
    calc |Y o| * |X h o| * (Real.exp (X f o) * Real.exp (s * X h o))
        ≤ |Y o| * |X h o| * (Real.exp (X f o) * (Real.exp (X h o) + Real.exp (-(X h o)))) := by
          gcongr
      _ = _ := by ring
  · have h1 : HasDerivAt (fun s : ℝ => X (f + s • h) o) (X h o) s := by
      have : (fun s : ℝ => X (f + s • h) o) = fun s => X f o + s * X h o := by
        ext s; simp
      rw [this]
      simpa using ((hasDerivAt_id s).mul_const (X h o)).const_add (X f o)
    have h2 := (h1.exp).const_mul (Y o)
    refine h2.congr_deriv ?_
    ring

/-- `∏ X(h)`。 -/
def M (X : V →ₗ[ℝ] (Ω → ℝ)) : List V → Ω → ℝ
  | [], _ => 1
  | h :: l, o => X h o * M X l o

/-- `∑ᵢ X(D hᵢ) ∏_{j≠i} X(hⱼ)`。 -/
def S (X : V →ₗ[ℝ] (Ω → ℝ)) (D : V →ₗ[ℝ] V) : List V → Ω → ℝ
  | [], _ => 0
  | h :: l, o => X (D h) o * M X l o + X h o * S X D l o

variable {D : V →ₗ[ℝ] V}

lemma good_M (hX : ∀ f, AEStronglyMeasurable (X f) ν)
    (h1 : ∀ f, Integrable (fun o => Real.exp (X f o)) ν) (l : List V) : Good ν X (M X l) := by
  induction l with
  | nil => intro f; simpa [M] using h1 f
  | cons h l ih =>
    have := ih.mul hX h
    intro f
    refine (this f).congr (Eventually.of_forall fun o => ?_)
    simp only [M]; ring

lemma good_S (hX : ∀ f, AEStronglyMeasurable (X f) ν)
    (h1 : ∀ f, Integrable (fun o => Real.exp (X f o)) ν) (l : List V) : Good ν X (S X D l) := by
  induction l with
  | nil => intro f; simp [S]
  | cons h l ih =>
    have := ((good_M hX h1 l).mul hX (D h)).add (ih.mul hX h)
    intro f
    refine (this f).congr (Eventually.of_forall fun o => ?_)
    simp only [S]; ring

/-- 归纳断言：`∫ (X(D f) ∏ X(hⱼ) + ∑ᵢ X(D hᵢ) ∏_{j≠i} X(hⱼ)) e^{X f} = 0`。 -/
theorem integral_eq_zero (hX : ∀ f, AEStronglyMeasurable (X f) ν)
    (h1 : ∀ f, Integrable (fun o => Real.exp (X f o)) ν)
    (hW : ∀ f, ∫ o, X (D f) o * Real.exp (X f o) ∂ν = 0) (l : List V) :
    ∀ f, ∫ o, (X (D f) o * M X l o + S X D l o) * Real.exp (X f o) ∂ν = 0 := by
  induction l with
  | nil => intro f; simpa [M, S] using hW f
  | cons h l ih =>
    intro f
    have hM := good_M hX h1 l
    have hS := good_S (D := D) hX h1 l
    have hY : Good ν X (fun o => M X l o * X (D f) o + S X D l o) := (hM.mul hX (D f)).add hS
    have hZ : Good ν X (fun o => M X l o * X (D h) o) := hM.mul hX (D h)
    have hd1 := hY.hasDerivAt hX f h
    have hd2 := hZ.hasDerivAt hX f h
    have hd3 := hd1.add ((hasDerivAt_id (0 : ℝ)).mul hd2)
    have hzero : (fun s : ℝ => ∫ o, (M X l o * X (D f) o + S X D l o) *
        Real.exp (X (f + s • h) o) ∂ν) + (id * fun s : ℝ => ∫ o, M X l o * X (D h) o *
        Real.exp (X (f + s • h) o) ∂ν) = fun _ => 0 := by
      ext s
      have := ih (f + s • h)
      rw [← this]
      simp only [Pi.add_apply, Pi.mul_apply, id]
      rw [← integral_const_mul, ← integral_add (hY _) ((hZ _).const_mul s)]
      refine integral_congr_ae (Eventually.of_forall fun o => ?_)
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hzero] at hd3
    have h2 := hd3.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simp only [id, zero_smul, add_zero, one_mul, zero_mul] at h2
    rw [← h2, ← integral_add ((hY.mul hX h) f) (hZ f)]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    simp only [M, S]
    ring

lemma M_ofFn {n : ℕ} (h : Fin n → V) (o : Ω) : M X (List.ofFn h) o = ∏ j, X (h j) o := by
  induction n with
  | zero => simp [M]
  | succ n ih => rw [List.ofFn_succ, M, ih, Fin.prod_univ_succ]

lemma S_ofFn {n : ℕ} (h : Fin n → V) (o : Ω) :
    S X D (List.ofFn h) o = ∑ i, ∏ j, X (Function.update h i (D (h i)) j) o := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [List.ofFn_succ, S, ih, Fin.sum_univ_succ, M_ofFn, Finset.mul_sum]
    congr 1
    · rw [Fin.prod_univ_succ, Function.update_self]
      rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst hij; simp
      · rw [Function.update_of_ne hij, Function.update_of_ne fun h => hij (Fin.succ_injective _ h)]

/-- **指数形式 ⟹ 矩形式。** -/
theorem moment (hX : ∀ f, AEStronglyMeasurable (X f) ν)
    (h1 : ∀ f, Integrable (fun o => Real.exp (X f o)) ν)
    (hW : ∀ f, ∫ o, X (D f) o * Real.exp (X f o) ∂ν = 0) {n : ℕ} (h : Fin n → V) :
    ∫ o, ∑ i, ∏ j, X (Function.update h i (D (h i)) j) o ∂ν = 0 := by
  have := integral_eq_zero hX h1 hW (List.ofFn h) 0
  simpa [S_ofFn] using this

end ExpWard

/-! ### 应用到 `𝒮'` 上的测度 -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 紧支的 Schwartz 函数。 -/
def testSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ 𝓢(E, ℝ) where
  carrier := {f | HasCompactSupport f}
  add_mem' := fun hf hg => HasCompactSupport.add hf hg
  zero_mem' := HasCompactSupport.zero
  smul_mem' := fun c _ hf => HasCompactSupport.smul_left (f := fun _ => c) hf

lemma contDiff_deltaStar (Δ : ℝ) (b : E) {f : E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deltaStar Δ b f) := by
  have hxi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xi b) := by
    unfold xi
    exact (((contDiff_const.inner ℝ contDiff_id).const_smul (2 : ℝ)).smul contDiff_id).sub
      ((contDiff_norm_sq ℝ).smul contDiff_const)
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => fderiv ℝ f x (xi b x) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply hxi
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E => ⟪b, x⟫ := contDiff_const.inner ℝ contDiff_id
  exact h1.neg.add ((contDiff_const.mul h2).mul hf)

lemma hasCompactSupport_deltaStar (Δ : ℝ) (b : E) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (deltaStar Δ b f) := by
  refine HasCompactSupport.intro hf fun x hx => ?_
  have h1 : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => hx (tsupport_fderiv_subset ℝ h')
  simp [deltaStar, h1, image_eq_zero_of_notMem_tsupport hx]

/-- `δ*_{ξ_b}` 作为紧支试验函数空间上的线性映射。 -/
noncomputable def deltaStarMap (Δ : ℝ) (b : E) : testSpace E →ₗ[ℝ] testSpace E where
  toFun f := ⟨(hasCompactSupport_deltaStar Δ b f.2).toSchwartzMap
    (contDiff_deltaStar Δ b f.1.smooth'), hasCompactSupport_deltaStar Δ b f.2⟩
  map_add' f g := by
    ext x
    have hf : DifferentiableAt ℝ f.1 x := f.1.differentiableAt
    have hg : DifferentiableAt ℝ g.1 x := g.1.differentiableAt
    show deltaStar Δ b (f.1 + g.1 : 𝓢(E, ℝ)) x = deltaStar Δ b f.1 x + deltaStar Δ b g.1 x
    have h : fderiv ℝ (fun y => f.1 y + g.1 y) x = fderiv ℝ f.1 x + fderiv ℝ g.1 x :=
      fderiv_fun_add hf hg
    have h' : fderiv ℝ (⇑(f.1 + g.1)) x = fderiv ℝ f.1 x + fderiv ℝ g.1 x := h
    simp only [deltaStar, h', ContinuousLinearMap.add_apply, SchwartzMap.add_apply]
    ring
  map_smul' c f := by
    ext x
    have hf : DifferentiableAt ℝ f.1 x := f.1.differentiableAt
    show deltaStar Δ b (c • f.1 : 𝓢(E, ℝ)) x = c * deltaStar Δ b f.1 x
    have h : fderiv ℝ (fun y => c • f.1 y) x = c • fderiv ℝ f.1 x := fderiv_fun_const_smul hf c
    have h' : fderiv ℝ (⇑(c • f.1)) x = c • fderiv ℝ f.1 x := h
    simp only [deltaStar, h', ContinuousLinearMap.smul_apply, SchwartzMap.smul_apply, smul_eq_mul]
    ring

/-- 场对紧支试验函数的配对。 -/
noncomputable def pairing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : testSpace E →ₗ[ℝ] (Field E → ℝ) where
  toFun f φ := φ f.1
  map_add' f g := by ext φ; exact map_add φ f.1 g.1
  map_smul' c f := by ext φ; exact map_smul φ c f.1

/-- **L2 层的接口**：逐点关联、标度不变、紧支试验函数的指数矩有限，以及指数形式的特殊共形
Ward 恒等式（定理 12.7 的原样）。 -/
structure ExpWardData (Δ : ℝ) (ν : Measure (Field E)) (S : ∀ n : ℕ, (Fin n → E) → ℝ) : Prop where
  corr : HasPointwiseCorrelations ν S
  inv : IsScaleInvariantField Δ ν
  exp_int : ∀ f : 𝓢(E, ℝ), HasCompactSupport f → Integrable (fun φ : Field E => Real.exp (φ f)) ν
  ward : ∀ (b : E) (f g : 𝓢(E, ℝ)), HasCompactSupport f → (∀ x, g x = deltaStar Δ b f x) →
    ∫ φ : Field E, φ g * Real.exp (φ f) ∂ν = 0

/-- 定理 12.7 的形式推出 L1 层的接口。 -/
theorem ExpWardData.scalingLimitData {Δ : ℝ} {ν : Measure (Field E)}
    {S : ∀ n : ℕ, (Fin n → E) → ℝ} (h : ExpWardData Δ ν S) : ScalingLimitData Δ ν S := by
  refine ⟨h.corr, h.inv, fun b n f g hf hg => ?_⟩
  have hX : ∀ f : testSpace E, AEStronglyMeasurable (pairing E f) ν := fun f =>
    (measurable_eval f.1).aestronglyMeasurable
  have key := ExpWard.moment (ν := ν) (X := pairing E) (D := deltaStarMap Δ b) hX
    (fun f => h.exp_int f.1 f.2)
    (fun f => h.ward b f.1 (deltaStarMap Δ b f).1 f.2 fun x => rfl)
    (fun i => ⟨f i, hf i⟩ : Fin n → testSpace E)
  have hgi : ∀ i, (deltaStarMap Δ b ⟨f i, hf i⟩ : testSpace E).1 = g i := fun i => by
    ext x; exact (hg i x).symm
  have hup : ∀ i j, (Function.update (fun i => (⟨f i, hf i⟩ : testSpace E)) i
      (deltaStarMap Δ b ⟨f i, hf i⟩) j).1 = Function.update f i (g i) j := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [hgi]
    · simp [Function.update_of_ne hij]
  have h2 : ∀ i (φ : Field E), (∏ j, pairing E (Function.update
      (fun i => (⟨f i, hf i⟩ : testSpace E)) i (deltaStarMap Δ b ⟨f i, hf i⟩) j) φ) =
      ∏ j, φ (Function.update f i (g i) j) := by
    intro i φ
    refine Finset.prod_congr rfl fun j _ => ?_
    show φ _ = _
    rw [hup]
  simp only [h2] at key
  rwa [integral_finsetSum _ fun i _ => h.corr.integrable_moment n _] at key

end ConformalPhi4
