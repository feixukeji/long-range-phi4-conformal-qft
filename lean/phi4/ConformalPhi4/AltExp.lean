/-
抽取因子的界：`e^{s₀} ∏_a (e^{e_a · s} - 1)` 的射流，由复耦合下 `exp (s₀ + y · s)` 的界（附录 B 的 B11 的前提）
与逐变量 Schwarz 引理得到，每个因子给出 `2 / R'`。
-/
import ConformalPhi4.Jet
import ConformalPhi4.IterDiff

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Jet

open IterDiff

variable {κ α : Type*} [DecidableEq α]

lemma sum_ind (𝒜 S : Finset α) (hS : S ⊆ 𝒜) (f : α → ℂ) :
    ∑ a ∈ 𝒜, ind S a * f a = ∑ a ∈ S, f a := by
  simp only [ind, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext a; simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

/-- 指数中的线性组合。 -/
noncomputable def lin (K : Finset κ) (s0 : ℝ → ℂ) (s : κ → ℝ → ℂ) (y : κ → ℂ) (t : ℝ) : ℂ :=
  s0 t + ∑ k ∈ K, y k * s k t

variable {K : Finset κ} {s0 : ℝ → ℂ} {s : κ → ℝ → ℂ} {t : ℝ}

lemma lin_d2 (h0 : D2at s0 t) (h : ∀ k ∈ K, D2at (s k) t) (y : κ → ℂ) : D2at (lin K s0 s y) t :=
  h0.add (D2at.sum K fun k hk => (d2at_const (y k) t).mul (h k hk))

lemma deriv_lin (h0 : D2at s0 t) (h : ∀ k ∈ K, D2at (s k) t) (y : κ → ℂ) :
    deriv (lin K s0 s y) t = lin K (deriv s0) (fun k => deriv (s k)) y t := by
  have h1 : ∀ k ∈ K, HasDerivAt (fun r => y k * s k r) (y k * deriv (s k) t) t := fun k hk =>
    (h k hk).diff.hasDerivAt.const_mul (y k)
  exact (h0.diff.hasDerivAt.fun_add (HasDerivAt.fun_sum h1)).deriv

lemma deriv2_lin (h0 : D2at s0 t) (h : ∀ k ∈ K, D2at (s k) t) (y : κ → ℂ) :
    deriv (deriv (lin K s0 s y)) t =
      lin K (deriv (deriv s0)) (fun k => deriv (deriv (s k))) y t := by
  have h2 : deriv (lin K s0 s y) =ᶠ[𝓝 t] lin K (deriv s0) (fun k => deriv (s k)) y := by
    have h3 : ∀ᶠ r in 𝓝 t, ∀ k ∈ K, DifferentiableAt ℝ (s k) r :=
      (Filter.eventually_all_finset K).2 fun k hk => (h k hk).1
    filter_upwards [h0.1, h3] with r h4 h5
    have h1 : ∀ k ∈ K, HasDerivAt (fun r => y k * s k r) (y k * deriv (s k) r) r := fun k hk =>
      (h5 k hk).hasDerivAt.const_mul (y k)
    exact (h4.hasDerivAt.fun_add (HasDerivAt.fun_sum h1)).deriv
  have h1 : ∀ k ∈ K, HasDerivAt (fun r => y k * deriv (s k) r) (y k * deriv (deriv (s k)) t) t :=
    fun k hk => (h k hk).2.hasDerivAt.const_mul (y k)
  rw [h2.deriv_eq]
  exact (h0.2.hasDerivAt.fun_add (HasDerivAt.fun_sum h1)).deriv

/-- 仿射的参数。 -/
noncomputable def par (𝒜 : Finset α) (b : κ → ℂ) (e : α → κ → ℂ) (z : α → ℂ) (k : κ) : ℂ :=
  b k + ∑ a ∈ 𝒜, z a * e a k

lemma lin_par_diff (𝒜 : Finset α) (b : κ → ℂ) (e : α → κ → ℂ) (s0 : ℝ → ℂ) (s : κ → ℝ → ℂ)
    (z : α → ℂ) (a : α) :
    Differentiable ℂ fun w => lin K s0 s (par 𝒜 b e (Function.update z a w)) t := by
  unfold lin par
  refine (differentiable_const _).fun_add (Differentiable.fun_sum fun k _ =>
    Differentiable.mul_const ((differentiable_const _).fun_add
      (Differentiable.fun_sum fun a' _ => Differentiable.mul_const ?_ _)) _)
  by_cases h : a' = a
  · subst h; simp only [Function.update_self]; exact differentiable_id
  · simp only [Function.update_of_ne h]; exact differentiable_const _

/-- **抽取因子的射流。** -/
theorem J_alt_exp (h0 : D2at s0 t) (h : ∀ k ∈ K, D2at (s k) t) (𝒜 : Finset α) (b : κ → ℂ)
    (e : α → κ → ℂ) {R R' B : ℝ} (hR' : 1 < R')
    (hbd : ∀ y : κ → ℂ, (∀ k ∈ K, ‖y k‖ ≤ R) → J (fun r => Complex.exp (lin K s0 s y r)) t ≤ B)
    (hy : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → ∀ k ∈ K, ‖par 𝒜 b e z k‖ ≤ R) :
    J (fun r => Complex.exp (lin K s0 s b r) *
        ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1)) t ≤ 3 * B * (2 / R') ^ 𝒜.card := by
  -- 代数恒等式
  have hexp : ∀ r, Complex.exp (lin K s0 s b r) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1) =
      ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card *
        Complex.exp (lin K s0 s (par 𝒜 b e (ind S)) r) := by
    intro r
    simp only [sub_eq_add_neg]
    rw [prod_add, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have h1 : lin K s0 s (par 𝒜 b e (ind S)) r =
        lin K s0 s b r + ∑ a ∈ S, ∑ k ∈ K, e a k * s k r := by
      unfold lin par
      rw [sum_comm, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [sum_ind 𝒜 S (mem_powerset.1 hS), add_mul, sum_mul]
    rw [h1, Complex.exp_add, Complex.exp_sum, prod_const]
    ring
  have hd := lin_d2 (K := K) h0 h
  set H : (α → ℂ) → ℝ → ℂ := fun z r => Complex.exp (lin K s0 s (par 𝒜 b e z) r) with hH
  have hHd : ∀ z, D2at (H z) t := fun z => (hd _).cexp
  have hB : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → J (H z) t ≤ B := fun z hz => hbd _ (hy z hz)
  have e1 : ∀ z, deriv (H z) t = Complex.exp (lin K s0 s (par 𝒜 b e z) t) *
      lin K (deriv s0) (fun k => deriv (s k)) (par 𝒜 b e z) t := fun z => by
    rw [hH, deriv_cexp (hd _), deriv_lin h0 h]
  have e2 : ∀ z, deriv (deriv (H z)) t = Complex.exp (lin K s0 s (par 𝒜 b e z) t) *
      (lin K (deriv s0) (fun k => deriv (s k)) (par 𝒜 b e z) t ^ 2 +
        lin K (deriv (deriv s0)) (fun k => deriv (deriv (s k))) (par 𝒜 b e z) t) := fun z => by
    rw [hH, deriv2_cexp (hd _), deriv_lin h0 h, deriv2_lin h0 h]
  have D0 := fun (s0 : ℝ → ℂ) (s : κ → ℝ → ℂ) => lin_par_diff (K := K) (t := t) 𝒜 b e s0 s
  have a0 : AnB (fun z => H z t) R' B := ⟨fun z _ a => (D0 _ _ z a).cexp.differentiableOn,
    fun z hz => (norm_le_J _ _).trans (hB z hz)⟩
  have a1 : AnB (fun z => deriv (H z) t) R' B := by
    simp only [e1]
    refine ⟨fun z _ a => ((D0 _ _ z a).cexp.fun_mul (D0 _ _ z a)).differentiableOn, fun z hz => ?_⟩
    rw [← e1]; exact (norm_deriv_le_J _ _).trans (hB z hz)
  have a2 : AnB (fun z => deriv (deriv (H z)) t) R' (2 * B) := by
    simp only [e2]
    refine ⟨fun z _ a => ((D0 _ _ z a).cexp.fun_mul
      (((D0 _ _ z a).fun_pow 2).fun_add (D0 _ _ z a))).differentiableOn, fun z hz => ?_⟩
    rw [← e2]
    exact (norm_deriv2_le_J _ _).trans (mul_le_mul_of_nonneg_left (hB z hz) (by norm_num))
  have b0 := norm_alt_le hR' 𝒜 a0
  have b1 := norm_alt_le hR' 𝒜 a1
  have b2 := norm_alt_le hR' 𝒜 a2
  -- 交错和的导数
  have hev : ∀ᶠ r in 𝓝 t, ∀ S ∈ 𝒜.powerset, DifferentiableAt ℝ (H (ind S)) r :=
    (Filter.eventually_all_finset _).2 fun S _ => (hHd _).1
  have c1 : (deriv fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * H (ind S) r) =ᶠ[𝓝 t]
      fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * deriv (H (ind S)) r := by
    filter_upwards [hev] with r h3
    exact (HasDerivAt.fun_sum fun S hS => (h3 S hS).hasDerivAt.const_mul _).deriv
  have c2 : deriv (deriv fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * H (ind S) r) t =
      ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * deriv (deriv (H (ind S))) t := by
    rw [c1.deriv_eq]
    exact (HasDerivAt.fun_sum fun S _ => (hHd (ind S)).2.hasDerivAt.const_mul _).deriv
  have hfun : (fun r => Complex.exp (lin K s0 s b r) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1)) =
      fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * H (ind S) r := funext hexp
  rw [hfun, J, c1.eq_of_nhds, c2]
  unfold alt at b0 b1 b2
  have h9 : 3 * B * (2 / R') ^ 𝒜.card = B * (2 / R') ^ 𝒜.card + B * (2 / R') ^ 𝒜.card +
    2 * B * (2 / R') ^ 𝒜.card / 2 := by ring
  rw [h9]
  exact add_le_add (add_le_add b0 b1) (div_le_div_of_nonneg_right b2 (by norm_num))

end Jet

end ConformalPhi4
