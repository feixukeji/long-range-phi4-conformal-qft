/-
§15.5 的截断函数与单位分解。

* `g1d`：一维函数 `g(α x_k + β)`；
* `trig`：`cos u`、`sin u` 的几何型的界；
* `ex_cut`：`a = cos(π χ/2)`、`b = sin(π χ/2)`，`a = 1` 于 `|x - z| ≥ r₂`，`a = 0` 于 `|x - z| ≤ r`，
  `|∂^l a| ≤ (C/(r₂ - r))^{|l|}`；
* `ex_part`：`L^J`-块的光滑单位分解。
-/
import ConformalPhi4.Compet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Filter Topology Set
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-- `x ↦ g(α x_k + β)`。 -/
noncomputable def g1d (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (k : Fin 3) (α β : ℝ) : Sm :=
  ⟨fun x => g (α * x k + β), hg.comp ((contDiff_const.mul (contDiff_apply ℝ ℝ k)).add contDiff_const)⟩

lemma deriv_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2

lemma pd_g1d {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k ν : Fin 3) (α β : ℝ) :
    pd ν (g1d g hg k α β) = if ν = k then α • g1d (deriv g) (deriv_smooth hg) k α β else 0 := by
  ext x
  rw [pd_apply]
  have h1 : HasFDerivAt (fun y : E3 => α * y k + β) (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.const_mul α).add_const β
  have h2 : HasDerivAt g (deriv g (α * x k + β)) (α * x k + β) := ((hg.differentiable (by simp)) _).hasDerivAt
  have h3 : HasFDerivAt (g1d g hg k α β : E3 → ℝ) (deriv g (α * x k + β) • (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)) x :=
    h2.comp_hasFDerivAt x h1
  rw [h3.fderiv]
  split_ifs with h
  · subst h
    show deriv g _ * (α * (Pi.single ν (1 : ℝ) : E3) ν) = α * deriv g _
    rw [Pi.single_eq_same]; ring
  · show deriv g _ * (α * (Pi.single ν (1 : ℝ) : E3) k) = 0
    rw [Pi.single_eq_of_ne (Ne.symm h)]; ring

/-- 几何型的界。 -/
lemma g1d_bdd : ∀ (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ}, (∀ m ≤ n, ∀ y, |iteratedDeriv m g y| ≤ M) → ∀ (k : Fin 3) (α β : ℝ),
    Bdd univ n M |α| (g1d g hg k α β)
  | n, g, hg, M, hM, k, α, β => fun l => by
    induction l using List.reverseRecOn generalizing g n with
    | nil =>
      intro _ x _
      have := hM 0 (Nat.zero_le _) (α * x k + β)
      rw [iteratedDeriv_zero] at this
      rw [List.length_nil, pow_zero, mul_one]; exact this
    | append_singleton l ν ih =>
      intro hl x hx
      rw [List.length_append, List.length_singleton] at hl
      rw [pw_append, show pw [ν] (g1d g hg k α β) = pd ν (g1d g hg k α β) from rfl, pd_g1d]
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
      split_ifs with h
      · have h1 := ih l.length (deriv g) (deriv_smooth hg) (fun m hm y => by rw [← iteratedDeriv_succ']; exact hM (m + 1) (by omega) y) le_rfl x hx
        rw [map_smul]
        show |α * _| ≤ _
        rw [abs_mul, List.length_append, List.length_singleton, pow_succ]
        nlinarith [abs_nonneg α]
      · rw [map_zero]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity

/-- 光滑阶梯函数的各阶导数有界。 -/
lemma st_bdd (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ m ≤ n, ∀ y, |iteratedDeriv m Real.smoothTransition y| ≤ M := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have key : ∀ m, ∃ M : ℝ, ∀ y, |iteratedDeriv m Real.smoothTransition y| ≤ M := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, fun y => by rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg y)]; exact Real.smoothTransition.le_one y⟩
    · have hc : Continuous (iteratedDeriv m Real.smoothTransition) := hsm.continuous_iteratedDeriv m (by exact_mod_cast le_top)
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max M 0, fun y => ?_⟩
      by_cases hy : y ∈ Icc (0 : ℝ) 1
      · exact (hM y hy).trans (le_max_left _ _)
      · have h1 : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 y] fun _ => c := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with hy | hy
          · exact ⟨0, by filter_upwards [Iio_mem_nhds hy] with t ht using Real.smoothTransition.zero_of_nonpos (le_of_lt ht)⟩
          · exact ⟨1, by filter_upwards [Ioi_mem_nhds hy] with t ht using Real.smoothTransition.one_of_one_le (le_of_lt ht)⟩
        obtain ⟨c, hc'⟩ := h1
        rw [hc'.iteratedDeriv_eq m, iteratedDeriv_const, if_neg hm.ne', abs_zero]
        exact le_max_right _ _
  choose M hM using key
  refine ⟨1 + ∑ m ∈ Finset.range (n + 1), |M m|, by have : 0 ≤ ∑ m ∈ Finset.range (n + 1), |M m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
                                                    linarith, fun m hm y => ?_⟩
  refine (hM m y).trans ((le_abs_self _).trans ?_)
  have := Finset.single_le_sum (f := fun m => |M m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  linarith

/-! ### `cos u` 与 `sin u` -/

noncomputable def cosS (u : Sm) : Sm := ⟨fun x => Real.cos ((u : E3 → ℝ) x), Real.contDiff_cos.comp (sm u)⟩
noncomputable def sinS (u : Sm) : Sm := ⟨fun x => Real.sin ((u : E3 → ℝ) x), Real.contDiff_sin.comp (sm u)⟩

lemma pd_cosS (ν : Fin 3) (u : Sm) : pd ν (cosS u) = -ml (sinS u) (pd ν u) := by
  ext x
  rw [pd_apply]
  have h := (Real.hasDerivAt_cos ((u : E3 → ℝ) x)).comp_hasFDerivAt x (sm_diff u x).hasFDerivAt
  have h' : HasFDerivAt (cosS u : E3 → ℝ) _ x := h
  rw [h'.fderiv]
  show -Real.sin _ * fderiv ℝ (u : E3 → ℝ) x _ = -(Real.sin _ * fderiv ℝ (u : E3 → ℝ) x _)
  ring

lemma pd_sinS (ν : Fin 3) (u : Sm) : pd ν (sinS u) = ml (cosS u) (pd ν u) := by
  ext x
  rw [pd_apply]
  have h := (Real.hasDerivAt_sin ((u : E3 → ℝ) x)).comp_hasFDerivAt x (sm_diff u x).hasFDerivAt
  have h' : HasFDerivAt (sinS u : E3 → ℝ) _ x := h
  rw [h'.fderiv]
  rfl

/-- `cos u`、`sin u` 的几何型的界。 -/
lemma trig {A lam : ℝ} (hA : 0 ≤ A) (hl : 0 ≤ lam) {u : Sm} : ∀ (n : ℕ), Bdd univ n A lam u →
    Bdd univ n 1 (n * ((A + 1) * lam)) (cosS u) ∧ Bdd univ n 1 (n * ((A + 1) * lam)) (sinS u)
  | 0, _ => by
    constructor
    · intro l h x _
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
      rw [List.length_nil, pow_zero, mul_one]; exact Real.abs_cos_le_one _
    · intro l h x _
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
      rw [List.length_nil, pow_zero, mul_one]; exact Real.abs_sin_le_one _
  | n + 1, hu => by
    obtain ⟨h1, h2⟩ := trig hA hl n (hu.mono subset_rfl (Nat.le_succ n) le_rfl hA hl le_rfl)
    have hd : ∀ ν, Bdd univ n (A * lam) lam (pd ν u) := fun ν => hu.pdv ν
    have key : ∀ (f g : Sm), Bdd univ n 1 (n * ((A + 1) * lam)) g → (∀ x, |(f : E3 → ℝ) x| ≤ 1) → (∀ ν, pd ν f = -ml g (pd ν u) ∨ pd ν f = ml g (pd ν u)) →
        Bdd univ (n + 1) 1 ((n + 1 : ℕ) * ((A + 1) * lam)) f := by
      intro f g hg hf hp l hl' x hx
      rcases List.eq_nil_or_concat l with rfl | ⟨l, ν, rfl⟩
      · simpa using hf x
      · rw [List.concat_eq_append] at hl' ⊢
        rw [List.length_append, List.length_singleton] at hl'
        rw [pw_append, show pw [ν] f = pd ν f from rfl, List.length_append, List.length_singleton]
        have h3 := Bdd.mul zero_le_one (by positivity) (by positivity) hl hg (hd ν) l (by omega) x hx
        have h4 : |(pw l (pd ν f) : E3 → ℝ) x| = |(pw l (ml g (pd ν u)) : E3 → ℝ) x| := by
          rcases hp ν with h | h
          · rw [h, map_neg]; exact abs_neg _
          · rw [h]
        rw [h4]
        refine h3.trans ?_
        rw [one_mul, one_mul, pow_succ, mul_comm]
        have h5 : n * ((A + 1) * lam) + lam ≤ (n + 1 : ℕ) * ((A + 1) * lam) := by push_cast; nlinarith [mul_nonneg hA hl]
        have h6 : A * lam ≤ (n + 1 : ℕ) * ((A + 1) * lam) := by
          push_cast; nlinarith [mul_nonneg hA hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg (by linarith : 0 ≤ A + 1) hl)]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h5 _) h6 (by positivity) (by positivity)
    exact ⟨key _ _ h2 (fun x => Real.abs_cos_le_one _) fun ν => Or.inl (pd_cosS ν u), key _ _ h1 (fun x => Real.abs_sin_le_one _) fun ν => Or.inr (pd_sinS ν u)⟩

/-! ### 截断函数 -/

/-- 光滑阶梯函数。 -/
noncomputable def st1 (k : Fin 3) (α β : ℝ) : Sm := g1d Real.smoothTransition Real.smoothTransition.contDiff k α β

/-- **截断函数。** -/
theorem ex_cut (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : E3) (r r₂ : ℝ), 0 ≤ r → r < r₂ → ∃ a b : Sm,
    (∀ x : E3, (a : E3 → ℝ) x ^ 2 + (b : E3 → ℝ) x ^ 2 = 1) ∧ (∀ x : E3, (a : E3 → ℝ) x = 0 → (b : E3 → ℝ) x = 1) ∧
    (∀ x : E3, r₂ < ‖x - z‖ → (a : E3 → ℝ) x = 1) ∧ (∀ x : E3, ‖x - z‖ ≤ r → (a : E3 → ℝ) x = 0) ∧
    Bdd univ n 1 (C / (r₂ - r)) a ∧ Bdd univ n 1 (C / (r₂ - r)) b := by
  obtain ⟨M, hM1, hM⟩ := st_bdd n
  have hπ : 0 < Real.pi := Real.pi_pos
  set A : ℝ := Real.pi / 2 * M ^ 6 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + n * ((A + 1) * 6), by have : (0 : ℝ) ≤ n * ((A + 1) * 6) := by positivity
                                    linarith, fun z r r₂ hr hrr => ?_⟩
  set W : ℝ := r₂ - r with hW
  have hW0 : 0 < W := by rw [hW]; linarith
  have hs : ∀ (k : Fin 3) (α β : ℝ), Bdd univ n M |α| (st1 k α β) := fun k α β => g1d_bdd n _ hM k α β
  -- 第 `k` 个坐标
  set p : Fin 3 → Sm := fun k => ml (st1 k (-W⁻¹) ((r₂ + z k) / W)) (st1 k W⁻¹ ((r₂ - z k) / W)) with hp
  have hpv : ∀ k (x : E3), (p k : E3 → ℝ) x = Real.smoothTransition ((r₂ - (x k - z k)) / W) * Real.smoothTransition ((r₂ + (x k - z k)) / W) := fun k x => by
    show Real.smoothTransition (-W⁻¹ * x k + (r₂ + z k) / W) * Real.smoothTransition (W⁻¹ * x k + (r₂ - z k) / W) = _
    congr 2 <;> field_simp <;> ring
  have hpb : ∀ k, Bdd univ n (M * M) (2 * W⁻¹) (p k) := fun k => by
    have := Bdd.mul (by linarith) (by linarith) (abs_nonneg _) (abs_nonneg _) (hs k (-W⁻¹) ((r₂ + z k) / W)) (hs k W⁻¹ ((r₂ - z k) / W))
    rw [abs_neg, abs_of_pos (inv_pos.2 hW0), ← two_mul] at this
    exact this
  set χ : Sm := ml (p 0) (ml (p 1) (p 2)) with hχ
  have hχb : Bdd univ n (M * M * (M * M * (M * M))) (2 * W⁻¹ + (2 * W⁻¹ + 2 * W⁻¹)) χ :=
    Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) (hpb 0) (Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) (hpb 1) (hpb 2))
  set u : Sm := (Real.pi / 2) • χ with hu
  have hub : Bdd univ n A (6 * W⁻¹) u := by
    have h1 := hχb.smul (Real.pi / 2)
    refine h1.mono subset_rfl le_rfl (le_of_eq ?_) (by positivity) (by positivity) (le_of_eq (by ring))
    rw [abs_of_pos (by positivity), hA]; ring
  obtain ⟨h1, h2⟩ := trig hA0 (by positivity) n hub
  have hlam : n * ((A + 1) * (6 * W⁻¹)) ≤ (1 + n * ((A + 1) * 6)) / W := by
    rw [div_eq_mul_inv]
    have : 0 < W⁻¹ := inv_pos.2 hW0
    nlinarith
  have hp01 : ∀ k x, 0 ≤ (p k : E3 → ℝ) x ∧ (p k : E3 → ℝ) x ≤ 1 := fun k x => by
    rw [hpv]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hχv : ∀ x, (χ : E3 → ℝ) x = (p 0 : E3 → ℝ) x * ((p 1 : E3 → ℝ) x * (p 2 : E3 → ℝ) x) := fun x => rfl
  have huv : ∀ x, (u : E3 → ℝ) x = Real.pi / 2 * (χ : E3 → ℝ) x := fun x => rfl
  have hχ01 : ∀ x, 0 ≤ (χ : E3 → ℝ) x ∧ (χ : E3 → ℝ) x ≤ 1 := fun x => by
    rw [hχv]
    obtain ⟨a0, a1⟩ := hp01 0 x; obtain ⟨b0, b1⟩ := hp01 1 x; obtain ⟨c0, c1⟩ := hp01 2 x
    exact ⟨by positivity, mul_le_one₀ a1 (by positivity) (mul_le_one₀ b1 c0 c1)⟩
  refine ⟨cosS u, sinS u, fun x => Real.cos_sq_add_sin_sq _, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    h1.mono subset_rfl le_rfl le_rfl zero_le_one (by positivity) hlam, h2.mono subset_rfl le_rfl le_rfl zero_le_one (by positivity) hlam⟩
  · show Real.sin ((u : E3 → ℝ) x) = 1
    have h3 : Real.sin ((u : E3 → ℝ) x) ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq ((u : E3 → ℝ) x)
      rw [show Real.cos ((u : E3 → ℝ) x) = 0 from hx] at this; linarith
    have h4 : 0 ≤ Real.sin ((u : E3 → ℝ) x) := by
      obtain ⟨a0, a1⟩ := hχ01 x
      refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> rw [huv] <;> nlinarith
    nlinarith
  · -- 区域之外
    show Real.cos ((u : E3 → ℝ) x) = 1
    have : ∃ k, r₂ < |x k - z k| := by
      by_contra h; push Not at h
      refine not_le.2 hx ((pi_norm_le_iff_of_nonneg (hr.trans hrr.le)).2 fun k => ?_)
      rw [Pi.sub_apply, Real.norm_eq_abs]; exact h k
    obtain ⟨k, hk⟩ := this
    have h3 : (p k : E3 → ℝ) x = 0 := by
      rw [hpv]
      rcases lt_abs.1 hk with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW0.le), zero_mul]
      · rw [Real.smoothTransition.zero_of_nonpos (x := (r₂ + (x k - z k)) / W) (div_nonpos_of_nonpos_of_nonneg (by linarith) hW0.le), mul_zero]
    have h4 : (χ : E3 → ℝ) x = 0 := by
      rw [hχv]; fin_cases k
      · have : (p 0 : E3 → ℝ) x = 0 := h3
        rw [this, zero_mul]
      · have : (p 1 : E3 → ℝ) x = 0 := h3
        rw [this, zero_mul, mul_zero]
      · have : (p 2 : E3 → ℝ) x = 0 := h3
        rw [this, mul_zero, mul_zero]
    rw [huv, h4, mul_zero, Real.cos_zero]
  · -- 内部
    show Real.cos ((u : E3 → ℝ) x) = 0
    have h3 : ∀ k, (p k : E3 → ℝ) x = 1 := fun k => by
      have h4 := abs_le.1 ((norm_le_pi_norm (x - z) k).trans hx)
      rw [Pi.sub_apply] at h4
      rw [hpv, Real.smoothTransition.one_of_one_le ((one_le_div hW0).2 (by linarith)), Real.smoothTransition.one_of_one_le ((one_le_div hW0).2 (by linarith)), one_mul]
    rw [huv, hχv, h3, h3, h3, one_mul, one_mul, mul_one, Real.cos_pi_div_two]

/-! ### 单位分解 -/

/-- 一维的单位分解。 -/
noncomputable def pu (t : ℝ) (k : Fin 3) (m : ℤ) : Sm := st1 k t⁻¹ (1 - m) - st1 k t⁻¹ (-m)

lemma pu_apply {t : ℝ} (ht : 0 < t) (k : Fin 3) (m : ℤ) (x : E3) :
    (pu t k m : E3 → ℝ) x = Real.smoothTransition (x k / t - m + 1) - Real.smoothTransition (x k / t - m) := by
  show Real.smoothTransition (t⁻¹ * x k + (1 - m)) - Real.smoothTransition (t⁻¹ * x k + -m) = _
  congr 2 <;> field_simp <;> ring

lemma pu_supp' {t : ℝ} (ht : 0 < t) (k : Fin 3) (m : ℤ) (x : E3) (h : (pu t k m : E3 → ℝ) x ≠ 0) : |x k - t * m| < t := by
  rw [pu_apply ht] at h
  by_contra h1
  push Not at h1
  have e : x k / t - m = (x k - t * m) / t := by field_simp
  rcases le_abs.1 h1 with h2 | h2
  · refine h ?_
    have : 1 ≤ x k / t - m := by rw [e, one_le_div ht]; linarith
    rw [Real.smoothTransition.one_of_one_le this, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · refine h ?_
    have : x k / t - m ≤ -1 := by rw [e, div_le_iff₀ ht]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : x k / t - m ≤ 0), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma pu_supp {t : ℝ} (ht : 0 < t) (k : Fin 3) (m : ℤ) (x : E3) (h : (pu t k m : E3 → ℝ) x ≠ 0) : |x k - t * m| ≤ t := (pu_supp' ht k m x h).le

/-- 望远镜求和。 -/
lemma pu_sum {t : ℝ} (ht : 0 < t) (k : Fin 3) (x : E3) {M : ℕ} (h : |x k / t| ≤ M) : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (pu t k m : E3 → ℝ) x = 1 := by
  simp only [pu_apply ht]
  set y := x k / t with hy
  set F : ℤ → ℝ := fun m => Real.smoothTransition (y - m) with hF
  have h1 : ∀ m : ℤ, Real.smoothTransition (y - m + 1) - Real.smoothTransition (y - m) = F (m - 1) - F m := fun m => by
    simp only [hF]; congr 2; push_cast; ring
  simp only [h1]
  have h2 : ∀ n : ℕ, ∑ m ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) + n), (F (m - 1) - F m) = F (-(M : ℤ) - 1) - F (-(M : ℤ) + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : Finset.Icc (-(M : ℤ)) (-(M : ℤ) + (n + 1 : ℕ)) = insert (-(M : ℤ) + (n + 1 : ℕ)) (Finset.Icc (-(M : ℤ)) (-(M : ℤ) + n)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      rw [e, Finset.sum_insert (by simp), ih]
      have e2 : -(M : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = -(M : ℤ) + n := by push_cast; ring
      rw [e2]; ring
  have h3 := h2 (2 * M)
  have e : -(M : ℤ) + ((2 * M : ℕ) : ℤ) = M := by push_cast; ring
  rw [e] at h3
  rw [h3]
  have h4 := abs_le.1 h
  simp only [hF]
  rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith), Real.smoothTransition.zero_of_nonpos (by push_cast; linarith), sub_zero]

/-- **`L^J`-块的单位分解。** -/
noncomputable def etS (t : ℝ) (Q : Blk) : Sm := ml (pu t 0 (Q.pos 0)) (ml (pu t 1 (Q.pos 1)) (pu t 2 (Q.pos 2)))

lemma etS_supp {t : ℝ} (ht : 0 < t) (Q : Blk) (x : E3) (h : (etS t Q : E3 → ℝ) x ≠ 0) (k : Fin 3) : |x k - t * Q.pos k| ≤ t := by
  have h1 : (pu t 0 (Q.pos 0) : E3 → ℝ) x * ((pu t 1 (Q.pos 1) : E3 → ℝ) x * (pu t 2 (Q.pos 2) : E3 → ℝ) x) ≠ 0 := h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨b, c⟩ := mul_ne_zero_iff.1 b
  fin_cases k
  · exact pu_supp ht 0 _ x a
  · exact pu_supp ht 1 _ x b
  · exact pu_supp ht 2 _ x c

theorem etS_sum {t : ℝ} (ht : 0 < t) (J : ℕ) (Cs : Finset Blk) (hlev : ∀ Q ∈ Cs, Q.lev = J) (x : E3)
    (hbig : ∀ Q : Blk, Q.lev = J → (∀ k, |x k - t * Q.pos k| ≤ t) → Q ∈ Cs) : ∑ Q ∈ Cs, (etS t Q : E3 → ℝ) x = 1 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k, |x k / t| ≤ M := by
    obtain ⟨M, hM⟩ := exists_nat_ge (∑ k, |x k / t|)
    exact ⟨M, fun k => (Finset.single_le_sum (f := fun k => |x k / t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans hM⟩
  set Bx : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M with hBx
  have h1 : ∑ a ∈ Bx, (etS t ⟨J, a⟩ : E3 → ℝ) x = 1 := by
    have h2 : ∀ a : Fin 3 → ℤ, (etS t ⟨J, a⟩ : E3 → ℝ) x = ∏ k, (pu t k (a k) : E3 → ℝ) x := fun a => by
      rw [Fin.prod_univ_three, mul_assoc]; rfl
    simp only [h2]
    have h3 := Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) M) (fun k m => (pu t k m : E3 → ℝ) x)
    rw [hBx, ← h3]
    exact Finset.prod_eq_one fun k _ => pu_sum ht k x (hM k)
  rw [← h1]
  have h3 : ∑ a ∈ Bx, (etS t ⟨J, a⟩ : E3 → ℝ) x = ∑ Q ∈ Bx.image fun a => (⟨J, a⟩ : Blk), (etS t Q : E3 → ℝ) x :=
    (Finset.sum_image (s := Bx) (f := fun Q => (etS t Q : E3 → ℝ) x) (g := fun a => (⟨J, a⟩ : Blk)) fun a _ b _ (h : (⟨J, a⟩ : Blk) = ⟨J, b⟩) => congrArg Blk.pos h).symm
  rw [h3, ← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := Bx.image _)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Q
  simp only [Finset.mem_filter]
  refine and_congr_left fun h4 => ?_
  have h5 := etS_supp ht Q x h4
  constructor
  · intro hQ
    refine Finset.mem_image.2 ⟨Q.pos, Fintype.mem_piFinset.2 fun k => ?_, Blk.ext (hlev Q hQ).symm rfl⟩
    -- 界
    have h6 : (pu t k (Q.pos k) : E3 → ℝ) x ≠ 0 := by
      have h1 : (pu t 0 (Q.pos 0) : E3 → ℝ) x * ((pu t 1 (Q.pos 1) : E3 → ℝ) x * (pu t 2 (Q.pos 2) : E3 → ℝ) x) ≠ 0 := h4
      obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h1
      obtain ⟨b, c⟩ := mul_ne_zero_iff.1 b
      fin_cases k
      · exact a
      · exact b
      · exact c
    have h7 := abs_lt.1 (pu_supp' ht k _ x h6)
    have h8 := abs_le.1 (hM k)
    rw [div_le_iff₀ ht, le_div_iff₀ ht] at h8
    have h9 : ((Q.pos k : ℤ) : ℝ) < (M : ℝ) + 1 := by nlinarith
    have h10 : -(M : ℝ) - 1 < ((Q.pos k : ℤ) : ℝ) := by nlinarith
    have h11 : (Q.pos k : ℤ) < (M : ℤ) + 1 := by exact_mod_cast h9
    have h12 : -(M : ℤ) - 1 < (Q.pos k : ℤ) := by exact_mod_cast h10
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro hQ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hQ
    exact hbig _ rfl h5

/-- 几何型的界。 -/
theorem etS_bdd (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ Q : Blk, Bdd univ n C t⁻¹ (etS t Q) := by
  obtain ⟨M, hM1, hM⟩ := st_bdd n
  refine ⟨(2 * M) ^ 3 * 3 ^ n, ?_, fun t ht Q => ?_⟩
  · have h1 : (1 : ℝ) ≤ (2 * M) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hs : ∀ (k : Fin 3) (β : ℝ), Bdd univ n M t⁻¹ (st1 k t⁻¹ β) := fun k β => by
    have := g1d_bdd n Real.smoothTransition.contDiff hM k t⁻¹ β
    rwa [abs_of_pos (inv_pos.2 ht)] at this
  have hp : ∀ k m, Bdd univ n (2 * M) t⁻¹ (pu t k m) := fun k m => by
    have := (hs k (1 - m)).sub (hs k (-m)); rwa [← two_mul] at this
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  have h1 := Bdd.mul (by positivity) (by positivity) ht'.le (by positivity) (hp 0 (Q.pos 0)) (Bdd.mul (by positivity) (by positivity) ht'.le ht'.le (hp 1 (Q.pos 1)) (hp 2 (Q.pos 2)))
  intro l hl x hx
  refine (h1 l hl x hx).trans ?_
  have e : t⁻¹ + (t⁻¹ + t⁻¹) = 3 * t⁻¹ := by ring
  rw [e, mul_pow]
  have h2 : (3 : ℝ) ^ l.length ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hl
  calc _ = (2 * M) ^ 3 * 3 ^ l.length * t⁻¹ ^ l.length := by ring
    _ ≤ _ := by gcongr

end FC

end Flow

end ConformalPhi4
