/-
沿直线的二阶射流：`g : ℝ → ℂ` 在 `t` 处的 `J g t = |g| + |g'| + |g''| / 2`。

活动度的范数 `‖K(X, φ)‖_h` 只用到二阶（命题 15.5 只要求 `D j`、`D² j` 的界），并且只用同一个方向：
`g(t) = K(X, φ + t f)`。[2] 的范数含九阶导数与任意方向，控制这里的量，所以以 [2] 的估计为输入时只会更弱。
本文件证明次可乘性、对 `exp`、倒数、对数的界。
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Topology Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Jet

/-- 在 `t` 处二次可导。 -/
def D2at (g : ℝ → ℂ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g s) ∧ DifferentiableAt ℝ (deriv g) t

/-- 射流的范数。 -/
noncomputable def J (g : ℝ → ℂ) (t : ℝ) : ℝ := ‖g t‖ + ‖deriv g t‖ + ‖deriv (deriv g) t‖ / 2

variable {f g : ℝ → ℂ} {t : ℝ}

lemma D2at.diff (h : D2at g t) : DifferentiableAt ℝ g t := h.1.self_of_nhds

lemma J_nonneg (g : ℝ → ℂ) (t : ℝ) : 0 ≤ J g t := by unfold J; positivity

lemma norm_le_J (g : ℝ → ℂ) (t : ℝ) : ‖g t‖ ≤ J g t := by
  unfold J; have := norm_nonneg (deriv g t); have := norm_nonneg (deriv (deriv g) t); linarith

lemma norm_deriv_le_J (g : ℝ → ℂ) (t : ℝ) : ‖deriv g t‖ ≤ J g t := by
  unfold J; have := norm_nonneg (g t); have := norm_nonneg (deriv (deriv g) t); linarith

lemma norm_deriv2_le_J (g : ℝ → ℂ) (t : ℝ) : ‖deriv (deriv g) t‖ ≤ 2 * J g t := by
  unfold J; have := norm_nonneg (g t); have := norm_nonneg (deriv g t); linarith

lemma D2at.of_eventuallyEq (h : D2at g t) (he : f =ᶠ[𝓝 t] g) : D2at f t :=
  ⟨by filter_upwards [h.1, he.eventuallyEq_nhds] with s h1 h2 using h1.congr_of_eventuallyEq h2,
    h.2.congr_of_eventuallyEq he.deriv⟩

lemma J_congr (he : f =ᶠ[𝓝 t] g) : J f t = J g t := by
  rw [J, J, he.eq_of_nhds, he.deriv_eq, he.deriv.deriv_eq]

lemma d2at_const (c : ℂ) (t : ℝ) : D2at (fun _ => c) t :=
  ⟨Eventually.of_forall fun _ => differentiableAt_const c, by
    simp only [deriv_const']; exact differentiableAt_const _⟩

@[simp] lemma J_const (c : ℂ) (t : ℝ) : J (fun _ => c) t = ‖c‖ := by
  simp [J]

/-! ### 加法 -/

lemma deriv_add_ev (hf : D2at f t) (hg : D2at g t) :
    deriv (fun s => f s + g s) =ᶠ[𝓝 t] fun s => deriv f s + deriv g s := by
  filter_upwards [hf.1, hg.1] with s h1 h2 using deriv_fun_add h1 h2

lemma D2at.add (hf : D2at f t) (hg : D2at g t) : D2at (fun s => f s + g s) t :=
  ⟨by filter_upwards [hf.1, hg.1] with s h1 h2 using h1.fun_add h2,
    (hf.2.fun_add hg.2).congr_of_eventuallyEq (deriv_add_ev hf hg)⟩

lemma J_add_le (hf : D2at f t) (hg : D2at g t) : J (fun s => f s + g s) t ≤ J f t + J g t := by
  have h1 : deriv (fun s => f s + g s) t = deriv f t + deriv g t := deriv_fun_add hf.diff hg.diff
  have h2 : deriv (deriv fun s => f s + g s) t = deriv (deriv f) t + deriv (deriv g) t := by
    rw [(deriv_add_ev hf hg).deriv_eq]; exact deriv_fun_add hf.2 hg.2
  rw [J, J, J, h1, h2]
  have h3 := norm_add_le (f t) (g t)
  have h4 := norm_add_le (deriv f t) (deriv g t)
  have h5 := norm_add_le (deriv (deriv f) t) (deriv (deriv g) t)
  linarith

/-! ### 乘法 -/

lemma deriv_mul_ev (hf : D2at f t) (hg : D2at g t) :
    deriv (fun s => f s * g s) =ᶠ[𝓝 t] fun s => deriv f s * g s + f s * deriv g s := by
  filter_upwards [hf.1, hg.1] with s h1 h2 using deriv_fun_mul h1 h2

lemma D2at.mul (hf : D2at f t) (hg : D2at g t) : D2at (fun s => f s * g s) t :=
  ⟨by filter_upwards [hf.1, hg.1] with s h1 h2 using h1.fun_mul h2,
    ((hf.2.fun_mul hg.diff).fun_add (hf.diff.fun_mul hg.2)).congr_of_eventuallyEq
      (deriv_mul_ev hf hg)⟩

lemma deriv2_mul (hf : D2at f t) (hg : D2at g t) : deriv (deriv fun s => f s * g s) t =
    deriv (deriv f) t * g t + 2 * (deriv f t * deriv g t) + f t * deriv (deriv g) t := by
  rw [(deriv_mul_ev hf hg).deriv_eq,
    deriv_fun_add (hf.2.fun_mul hg.diff) (hf.diff.fun_mul hg.2), deriv_fun_mul hf.2 hg.diff,
    deriv_fun_mul hf.diff hg.2]
  ring

/-- **次可乘性。** -/
lemma J_mul_le (hf : D2at f t) (hg : D2at g t) : J (fun s => f s * g s) t ≤ J f t * J g t := by
  have h1 : deriv (fun s => f s * g s) t = deriv f t * g t + f t * deriv g t :=
    deriv_fun_mul hf.diff hg.diff
  rw [J, J, J, h1, deriv2_mul hf hg, norm_mul]
  have h3 := norm_add_le (deriv f t * g t) (f t * deriv g t)
  have h4 := norm_add₃_le (a := deriv (deriv f) t * g t) (b := 2 * (deriv f t * deriv g t))
    (c := f t * deriv (deriv g) t)
  simp only [norm_mul, Complex.norm_ofNat] at h3 h4
  have := norm_nonneg (f t); have := norm_nonneg (g t)
  have := norm_nonneg (deriv f t); have := norm_nonneg (deriv g t)
  have := norm_nonneg (deriv (deriv f) t); have := norm_nonneg (deriv (deriv g) t)
  have p1 : 0 ≤ ‖deriv f t‖ * ‖deriv (deriv g) t‖ := by positivity
  have p2 : 0 ≤ ‖deriv (deriv f) t‖ * ‖deriv g t‖ := by positivity
  have p3 : 0 ≤ ‖deriv (deriv f) t‖ * ‖deriv (deriv g) t‖ := by positivity
  nlinarith

lemma D2at.neg (hg : D2at g t) : D2at (fun s => -g s) t := by
  have := (d2at_const (-1) t).mul hg
  simpa only [neg_one_mul] using this

lemma J_neg (g : ℝ → ℂ) (t : ℝ) : J (fun s => -g s) t = J g t := by
  have h1 : deriv (fun s => -g s) = fun s => -deriv g s := by funext s; exact deriv.fun_neg
  rw [J, J, h1]
  have h2 : deriv (fun s => -deriv g s) t = -deriv (deriv g) t := deriv.fun_neg
  rw [h2, norm_neg, norm_neg, norm_neg]

lemma D2at.sub (hf : D2at f t) (hg : D2at g t) : D2at (fun s => f s - g s) t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma J_sub_le (hf : D2at f t) (hg : D2at g t) : J (fun s => f s - g s) t ≤ J f t + J g t := by
  have h1 := J_add_le hf hg.neg
  rw [J_neg] at h1
  simpa only [sub_eq_add_neg] using h1

lemma J_smul_le (c : ℂ) (hg : D2at g t) : J (fun s => c * g s) t ≤ ‖c‖ * J g t := by
  have := J_mul_le (d2at_const c t) hg
  rwa [J_const] at this

lemma D2at.sum {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    D2at (fun r => ∑ i ∈ s, a i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d2at_const 0 t
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma J_sum_le {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    J (fun r => ∑ i ∈ s, a i r) t ≤ ∑ i ∈ s, J (a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (J_add_le (h i (mem_insert_self _ _))
      (D2at.sum s fun j hj => h j (mem_insert_of_mem hj))).trans
      (add_le_add le_rfl (ih fun j hj => h j (mem_insert_of_mem hj)))

lemma D2at.prod {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    D2at (fun r => ∏ i ∈ s, a i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d2at_const 1 t
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma J_prod_le {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    J (fun r => ∏ i ∈ s, a i r) t ≤ ∏ i ∈ s, J (a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (J_mul_le (h i (mem_insert_self _ _))
      (D2at.prod s fun j hj => h j (mem_insert_of_mem hj))).trans
      (mul_le_mul_of_nonneg_left (ih fun j hj => h j (mem_insert_of_mem hj)) (J_nonneg _ _))

/-! ### 指数、倒数、对数 -/

lemma deriv_exp_ev (hg : D2at g t) :
    deriv (fun s => Complex.exp (g s)) =ᶠ[𝓝 t] fun s => Complex.exp (g s) * deriv g s := by
  filter_upwards [hg.1] with s h1 using h1.hasDerivAt.cexp.deriv

lemma D2at.cexp (hg : D2at g t) : D2at (fun s => Complex.exp (g s)) t :=
  ⟨by filter_upwards [hg.1] with s h1 using h1.cexp,
    (hg.diff.cexp.fun_mul hg.2).congr_of_eventuallyEq (deriv_exp_ev hg)⟩

lemma deriv_cexp (hg : D2at g t) :
    deriv (fun s => Complex.exp (g s)) t = Complex.exp (g t) * deriv g t := (deriv_exp_ev hg).eq_of_nhds

lemma deriv2_cexp (hg : D2at g t) : deriv (deriv fun s => Complex.exp (g s)) t =
    Complex.exp (g t) * (deriv g t ^ 2 + deriv (deriv g) t) := by
  rw [(deriv_exp_ev hg).deriv_eq, deriv_fun_mul hg.diff.cexp hg.2, deriv_cexp hg]
  ring

lemma deriv_inv_ev (hg : D2at g t) (h0 : g t ≠ 0) :
    deriv (fun s => (g s)⁻¹) =ᶠ[𝓝 t] fun s => -((g s)⁻¹ * (g s)⁻¹ * deriv g s) := by
  have h1 : ∀ᶠ s in 𝓝 t, g s ≠ 0 := hg.diff.continuousAt.eventually_ne h0
  filter_upwards [hg.1, h1] with s h2 h3
  rw [(h2.hasDerivAt.fun_inv h3).deriv]; field_simp

lemma D2at.inv (hg : D2at g t) (h0 : g t ≠ 0) : D2at (fun s => (g s)⁻¹) t := by
  have h1 : ∀ᶠ s in 𝓝 t, g s ≠ 0 := hg.diff.continuousAt.eventually_ne h0
  refine ⟨by filter_upwards [hg.1, h1] with s h2 h3 using h2.fun_inv h3, ?_⟩
  exact (((hg.diff.fun_inv h0).fun_mul (hg.diff.fun_inv h0)).fun_mul hg.2).fun_neg.congr_of_eventuallyEq
    (deriv_inv_ev hg h0)

/-- 倒数的界，由 `v = 1 - u v`，`u = g - 1`。 -/
lemma J_inv_le (hg : D2at g t) {θ : ℝ} (hθ : θ < 1) (h : J (fun s => g s - 1) t ≤ θ) :
    g t ≠ 0 ∧ J (fun s => (g s)⁻¹) t ≤ (1 - θ)⁻¹ := by
  have h0 : g t ≠ 0 := by
    intro h0
    have h1 := (norm_le_J (fun s => g s - 1) t).trans h
    rw [h0, zero_sub, norm_neg, norm_one] at h1
    linarith
  refine ⟨h0, ?_⟩
  have h1 : ∀ᶠ s in 𝓝 t, g s ≠ 0 := hg.diff.continuousAt.eventually_ne h0
  have hv := hg.inv h0
  have hu := hg.sub (d2at_const 1 t)
  have h2 : (fun s => (g s)⁻¹) =ᶠ[𝓝 t] fun s => 1 - (g s - 1) * (g s)⁻¹ := by
    filter_upwards [h1] with s h3
    field_simp; ring
  have h3 : J (fun s => (g s)⁻¹) t ≤ 1 + θ * J (fun s => (g s)⁻¹) t := by
    calc J (fun s => (g s)⁻¹) t = J (fun s => 1 - (g s - 1) * (g s)⁻¹) t := J_congr h2
      _ ≤ J (fun _ => (1 : ℂ)) t + J (fun s => (g s - 1) * (g s)⁻¹) t :=
          J_sub_le (d2at_const 1 t) (hu.mul hv)
      _ ≤ 1 + J (fun s => g s - 1) t * J (fun s => (g s)⁻¹) t := by
          rw [J_const, norm_one]; exact add_le_add le_rfl (J_mul_le hu hv)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right h (J_nonneg _ _))
  rw [← one_div, le_div_iff₀ (by linarith)]
  linarith

end Jet

end ConformalPhi4
