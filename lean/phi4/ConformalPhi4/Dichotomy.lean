/-
第 12.3 节的抽象部分（L3 层），不涉及场论。

  * `exists_stable_coefficient`：命题 12.4 证明中的线性二分。空间写成 `ℝ × V`，第一个分量是
    膨胀方向 `μ`，`V` 不要求完备。
  * `stable_of_bounded_pairing`：一个对 `N` 有界的测试迫使膨胀方向的系数为零。
  * `two_coefficients`：命题 12.6，由一个测试得到 `α₂ = 0` 与 `α₄` 的衰减。
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Dichotomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 前 `N` 步的复合。 -/
def it (T : ℕ → (ℝ × V) →ₗ[ℝ] (ℝ × V)) : ℕ → (ℝ × V) →ₗ[ℝ] (ℝ × V)
  | 0 => LinearMap.id
  | N + 1 => (T N).comp (it T N)

/-- 膨胀方向的单位向量。 -/
def e (V : Type*) [NormedAddCommGroup V] : ℝ × V := (1, 0)

/-- 线性化映射的假设：`V` 分量收缩，`ℝ` 分量近似乘以 `lam k ≥ Λ₀`，`ρ + η ≤ Λ₀`，`ρ ≥ 1`。
（文中 `κ = 1 - ε`，`η = ε^{1/2}`，`lam = L^{(3+ε)/2}`。） -/
structure Hyp (T : ℕ → (ℝ × V) →ₗ[ℝ] (ℝ × V)) (lam : ℕ → ℝ) (κ η ρ : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1
  ρ_gt : 1 < ρ
  gap : ∀ k, ρ + η ≤ lam k
  contract : ∀ k u, ‖(T k u).2‖ ≤ κ * ‖u‖
  expand : ∀ k u, |(T k u).1 - lam k * u.1| ≤ η * ‖u‖

variable {T : ℕ → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {lam : ℕ → ℝ} {κ η ρ : ℝ}

lemma Hyp.cone (h : Hyp T lam κ η ρ) (k : ℕ) {w : ℝ × V} (hw : ‖w.2‖ ≤ |w.1|) :
    ρ * |w.1| ≤ |(T k w).1| ∧ ‖(T k w).2‖ ≤ |(T k w).1| := by
  have hn : ‖w‖ = |w.1| := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact max_eq_left hw
  have h1 := h.expand k w
  have h2 := h.contract k w
  rw [hn] at h1 h2
  have h3 : |lam k * w.1| ≤ |(T k w).1| + η * |w.1| := by
    have := abs_sub_abs_le_abs_sub (lam k * w.1) (T k w).1
    rw [abs_sub_comm] at this
    linarith
  have hw0 : 0 ≤ |w.1| := abs_nonneg _
  have h4 : (ρ + η) * |w.1| ≤ |lam k * w.1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((h.gap k).trans (le_abs_self _)) hw0
  have h5 : ρ * |w.1| ≤ |(T k w).1| := by linarith
  refine ⟨h5, h2.trans (le_trans ?_ h5)⟩
  exact mul_le_mul_of_nonneg_right (h.κ_le.trans h.ρ_gt.le) hw0

/-- 进入锥以后按 `ρ` 的幂增长。 -/
lemma Hyp.cone_iterate (h : Hyp T lam κ η ρ) {w : ℝ × V} {k : ℕ}
    (hw : ‖(it T k w).2‖ ≤ |(it T k w).1|) (n : ℕ) :
    ρ ^ n * |(it T k w).1| ≤ |(it T (k + n) w).1| ∧
      ‖(it T (k + n) w).2‖ ≤ |(it T (k + n) w).1| := by
  have hρ : 0 < ρ := one_pos.trans h.ρ_gt
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    have := h.cone (k + n) ih.2
    refine ⟨?_, this.2⟩
    calc ρ ^ (n + 1) * |(it T k w).1| = ρ * (ρ ^ n * |(it T k w).1|) := by ring
      _ ≤ ρ * |(it T (k + n) w).1| := mul_le_mul_of_nonneg_left ih.1 hρ.le
      _ ≤ _ := this.1

/-- 膨胀方向：`|D_N| ≥ ρ^N`。 -/
lemma Hyp.expand_e (h : Hyp T lam κ η ρ) (N : ℕ) : ρ ^ N ≤ |(it T N (e V)).1| := by
  have := (h.cone_iterate (w := e V) (k := 0) (by simp [it, e]) N).1
  simpa [it, e] using this

/-- **线性二分**（命题 12.4）：每个 `u` 有系数 `c`，使 `u - c e` 的轨道按 `κ^N` 衰减。 -/
theorem exists_stable_coefficient (h : Hyp T lam κ η ρ) (u : ℝ × V)
    (hcont : ∀ k, Continuous fun c : ℝ => it T k (u - c • e V)) :
    ∃ c : ℝ, ∀ N, ‖it T N (u - c • e V)‖ ≤ κ ^ N * ‖u - c • e V‖ := by
  have hρ : 0 < ρ := one_pos.trans h.ρ_gt
  set D : ℕ → ℝ := fun N => (it T N (e V)).1 with hD
  have hD0 : ∀ N, D N ≠ 0 := fun N h0 => by
    have := h.expand_e N
    rw [show (it T N (e V)).1 = 0 from h0, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  set c : ℕ → ℝ := fun N => (it T N u).1 / D N with hc
  have hzero : ∀ N, (it T N (u - c N • e V)).1 = 0 := by
    intro N
    rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    show _ - (it T N u).1 / D N * D N = 0
    rw [div_mul_cancel₀ _ (hD0 N), sub_self]
  -- 到第 `N` 步之前一直在锥外
  have hout : ∀ N k, k ≤ N →
      |(it T k (u - c N • e V)).1| ≤ ‖(it T k (u - c N • e V)).2‖ := by
    intro N k hk
    by_contra hlt
    push Not at hlt
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 := (h.cone_iterate hlt.le n).1
    rw [hzero (k + n), abs_zero] at h1
    have h2 : 0 < |(it T k (u - c (k + n) • e V)).1| := (norm_nonneg _).trans_lt hlt
    exact absurd h1 (not_le.2 (by positivity))
  have hdec : ∀ N k, k ≤ N →
      ‖it T k (u - c N • e V)‖ ≤ κ ^ k * ‖u - c N • e V‖ := by
    intro N k
    induction k with
    | zero => intro _; simp [it]
    | succ k ih =>
      intro hk
      have h1 := hout N (k + 1) hk
      have h2 : ‖it T (k + 1) (u - c N • e V)‖ = ‖(it T (k + 1) (u - c N • e V)).2‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact max_eq_right h1
      rw [h2]
      calc ‖(it T (k + 1) (u - c N • e V)).2‖ ≤ κ * ‖it T k (u - c N • e V)‖ := h.contract k _
        _ ≤ κ * (κ ^ k * ‖u - c N • e V‖) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) h.κ_nonneg
        _ = _ := by ring
  -- `c N` 有界，取收敛子列
  have hbdd : ∀ N, c N ∈ Set.Icc (u.1 - ‖u.2‖) (u.1 + ‖u.2‖) := by
    intro N
    have h1 := hout N 0 (Nat.zero_le _)
    simp only [it, LinearMap.id_apply, e, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd,
      smul_eq_mul, mul_one, smul_zero, sub_zero] at h1
    have := abs_le.1 h1
    constructor <;> linarith [this.1, this.2]
  obtain ⟨c₀, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbdd
  refine ⟨c₀, fun k => ?_⟩
  have h1 : Tendsto (fun n => ‖it T k (u - c (φ n) • e V)‖) atTop
      (𝓝 ‖it T k (u - c₀ • e V)‖) := (((hcont k).tendsto c₀).comp hlim).norm
  have h2 : Tendsto (fun n => κ ^ k * ‖u - c (φ n) • e V‖) atTop
      (𝓝 (κ ^ k * ‖u - c₀ • e V‖)) := by
    have h3 : Continuous fun c : ℝ => u - c • e V := by fun_prop
    exact (((h3.tendsto c₀).comp hlim).norm).const_mul _
  refine le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
  exact hdec _ _ (hn.trans hφ.le_apply)

/-- `c ↦ it T k (u - c e)` 总是连续的（有限维方向）。 -/
lemma continuous_line (T : ℕ → (ℝ × V) →ₗ[ℝ] (ℝ × V)) (u : ℝ × V) (k : ℕ) :
    Continuous fun c : ℝ => it T k (u - c • e V) := by
  have : (fun c : ℝ => it T k (u - c • e V)) = fun c => it T k u - c • it T k (e V) := by
    ext1 c; rw [map_sub, map_smul]
  rw [this]
  exact continuous_const.sub (continuous_id.smul continuous_const)

/-- **系数为零**（命题 12.4 的第二半）。`ℓ N` 是第 `N` 步的取值 `⟨f₁; ·⟩`，一致有界；沿膨胀方向
`|ℓ N (it N e)| ≥ c₀ |D_N|`；若 `ℓ N (it N u)` 对 `N` 有界，则 `u` 的轨道本身按 `κ^N` 衰减。 -/
theorem stable_of_bounded_pairing (h : Hyp T lam κ η ρ) (u : ℝ × V)
    {ℓ : ℕ → (ℝ × V) →ₗ[ℝ] ℝ} {Cℓ c₀ B : ℝ} (hc₀ : 0 < c₀) (hℓ : ∀ N v, |ℓ N v| ≤ Cℓ * ‖v‖)
    (hCℓ : 0 ≤ Cℓ) (hlow : ∀ N, c₀ * |(it T N (e V)).1| ≤ |ℓ N (it T N (e V))|)
    (hbd : ∀ N, |ℓ N (it T N u)| ≤ B) : ∀ N, ‖it T N u‖ ≤ κ ^ N * ‖u‖ := by
  obtain ⟨c, hc⟩ := exists_stable_coefficient h u (continuous_line T u)
  suffices hc0 : c = 0 by simpa [hc0] using hc
  by_contra hne
  have hρ : 1 < ρ := h.ρ_gt
  -- `|c| c₀ ρ^N ≤ B + Cℓ ‖u - c e‖`
  have key : ∀ N, |c| * c₀ * ρ ^ N ≤ B + Cℓ * ‖u - c • e V‖ := by
    intro N
    have h1 : ℓ N (it T N (u - c • e V)) = ℓ N (it T N u) - c * ℓ N (it T N (e V)) := by
      simp only [map_sub, map_smul, smul_eq_mul]
    have h2 : |c * ℓ N (it T N (e V))| ≤ |ℓ N (it T N u)| + |ℓ N (it T N (u - c • e V))| := by
      have : c * ℓ N (it T N (e V)) = ℓ N (it T N u) - ℓ N (it T N (u - c • e V)) := by
        rw [h1]; ring
      rw [this]; exact abs_sub _ _
    have h3 : |ℓ N (it T N (u - c • e V))| ≤ Cℓ * ‖u - c • e V‖ := by
      refine (hℓ N _).trans (mul_le_mul_of_nonneg_left ((hc N).trans ?_) hCℓ)
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.κ_nonneg h.κ_le)
    have h4 : |c| * c₀ * ρ ^ N ≤ |c * ℓ N (it T N (e V))| := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hlow N)) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (h.expand_e N) hc₀.le
    linarith [hbd N]
  have hpos : 0 < |c| * c₀ := mul_pos (abs_pos.2 hne) hc₀
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hpos).eventually_gt_atTop
    (B + Cℓ * ‖u - c • e V‖) |>.exists
  exact absurd (key N) (not_le.2 hN)

/-- **两个系数**（命题 12.6）。`J_N = α₂ a_N G₂(N) + α₄ b_N G₄(N) + r_N`，`a_N → ∞`，
`b_N/a_N → 0`，`G₂, G₄ ≥ c > 0`，`G₄ ≤ C`，`|J_N|, |r_N| ≤ C q^N`，`0 ≤ q ≤ 1`。则 `α₂ = 0`，且
`|α₄| b_N ≤ (2C/c) q^N`。（`a_N = Λ³∏λ₂`，`b_N = Λ³∏λ₄`。） -/
theorem two_coefficients {α₂ α₄ c C q : ℝ} {a b G₂ G₄ r J : ℕ → ℝ} (hc : 0 < c) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hC : 0 ≤ C) (ha : Tendsto a atTop atTop) (hb : ∀ N, 0 ≤ b N)
    (hba : Tendsto (fun N => b N / a N) atTop (𝓝 0)) (hG₂ : ∀ N, c ≤ G₂ N) (hG₄ : ∀ N, c ≤ G₄ N)
    (hG₄' : ∀ N, G₄ N ≤ C) (hJ : ∀ N, |J N| ≤ C * q ^ N) (hr : ∀ N, |r N| ≤ C * q ^ N)
    (hid : ∀ N, J N = α₂ * a N * G₂ N + α₄ * b N * G₄ N + r N) :
    α₂ = 0 ∧ ∀ N, |α₄| * b N ≤ 2 * C / c * q ^ N := by
  have hq : ∀ N : ℕ, C * q ^ N ≤ C := fun N => mul_le_of_le_one_right hC (pow_le_one₀ hq0 hq1)
  have h2 : α₂ = 0 := by
    have hlim : Tendsto (fun N => 2 * C / a N + |α₄| * C * (b N / a N)) atTop (𝓝 0) := by
      simpa using (ha.const_div_atTop (2 * C)).add (hba.const_mul (|α₄| * C))
    have hle : ∀ᶠ N in atTop, |α₂| * c ≤ 2 * C / a N + |α₄| * C * (b N / a N) := by
      filter_upwards [ha.eventually_gt_atTop 0] with N haN
      have h3 : α₂ * a N * G₂ N = J N - r N - α₄ * b N * G₄ N := by rw [hid N]; ring
      have h4 : |α₂ * a N * G₂ N| ≤ 2 * C + |α₄| * b N * C := by
        rw [h3]
        have h5 : |J N - r N - α₄ * b N * G₄ N| ≤ |J N| + |r N| + |α₄ * b N * G₄ N| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have h6 : |α₄ * b N * G₄ N| ≤ |α₄| * b N * C := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hb N), abs_of_pos (hc.trans_le (hG₄ N))]
          exact mul_le_mul_of_nonneg_left (hG₄' N) (mul_nonneg (abs_nonneg _) (hb N))
        linarith [(hJ N).trans (hq N), (hr N).trans (hq N)]
      have h7 : |α₂| * c * a N ≤ |α₂ * a N * G₂ N| := by
        rw [abs_mul, abs_mul, abs_of_pos haN, abs_of_pos (hc.trans_le (hG₂ N))]
        have := mul_le_mul_of_nonneg_left (hG₂ N) (mul_nonneg (abs_nonneg α₂) haN.le)
        linarith
      have h8 : |α₂| * c ≤ (2 * C + |α₄| * b N * C) / a N := by
        rw [le_div_iff₀ haN]; exact h7.trans h4
      refine h8.trans (le_of_eq ?_)
      field_simp
    have h9 : |α₂| * c ≤ 0 := ge_of_tendsto hlim hle
    have h10 : |α₂| ≤ 0 := by
      by_contra hlt
      exact absurd h9 (not_le.2 (mul_pos (not_le.1 hlt) hc))
    exact abs_nonpos_iff.1 h10
  refine ⟨h2, fun N => ?_⟩
  have h3 : α₄ * b N * G₄ N = J N - r N := by rw [hid N, h2]; ring
  have h4 : |α₄| * b N * c ≤ 2 * (C * q ^ N) := by
    calc |α₄| * b N * c ≤ |α₄| * b N * G₄ N :=
          mul_le_mul_of_nonneg_left (hG₄ N) (mul_nonneg (abs_nonneg _) (hb N))
      _ = |α₄ * b N * G₄ N| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hb N), abs_of_pos (hc.trans_le (hG₄ N))]
      _ = |J N - r N| := by rw [h3]
      _ ≤ |J N| + |r N| := abs_sub _ _
      _ ≤ _ := by linarith [hJ N, hr N]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end Dichotomy

end ConformalPhi4
