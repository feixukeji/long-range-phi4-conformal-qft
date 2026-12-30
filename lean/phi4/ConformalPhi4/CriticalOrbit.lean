/-
引理 8.1（临界轨道）的抽象形式。

[2] 用 Banach 不动点定理构造临界流形，而所在的空间不完备（Abdesselam 指出）。第 4 稿改用打靶法。
这里证明打靶法只需要：余项有界、连续，`V` 分量保持在球中，以及 Lipschitz 界。`V` 不要求完备。

对应：`u = (μ, v)`，`v = (g̃, R, w)`；`lam = L^{(3+ε)/2}`；`rho` 是 [2] (6.5) 的 `ρ̃`；
`U` 是其余分量的一步映射。前提来自 [2] 的 (6.4)–(6.7)、(6.15)、(6.16)、Lemma 5.9、Lemma 6.1、6.4。
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace CriticalOrbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 盒 `|μ| ≤ r`，`‖v‖ ≤ r'`。 -/
def box (V : Type*) [NormedAddCommGroup V] (r r' : ℝ) : Set (ℝ × V) :=
  {u | |u.1| ≤ r ∧ ‖u.2‖ ≤ r'}

/-- 一步映射 `(μ, v) ↦ (lam μ + ρ̃(μ,v), U(μ,v))`。 -/
def step (lam : ℝ) (rho : ℝ × V → ℝ) (U : ℝ × V → V) (u : ℝ × V) : ℝ × V :=
  (lam * u.1 + rho u, U u)

/-- 存在性的前提。 -/
structure FlowHyp (lam : ℝ) (rho : ℝ × V → ℝ) (U : ℝ × V → V) (r r' δ : ℝ) : Prop where
  r_pos : 0 < r
  lam_pos : 0 < lam
  gap : r + δ < lam * r
  rho_bound : ∀ u ∈ box V r r', |rho u| ≤ δ
  U_maps : ∀ u ∈ box V r r', ‖U u‖ ≤ r'
  rho_cont : ContinuousOn rho (box V r r')
  U_cont : ContinuousOn U (box V r r')

variable {lam : ℝ} {rho : ℝ × V → ℝ} {U : ℝ × V → V} {r r' δ : ℝ}

/-- 把 `μ` 截到 `[-r, r]`。 -/
def clamp (r : ℝ) (u : ℝ × V) : ℝ × V := (max (-r) (min r u.1), u.2)

lemma continuous_clamp (r : ℝ) : Continuous (clamp (V := V) r) := by
  unfold clamp; fun_prop

lemma clamp_mem (hr : 0 < r) {u : ℝ × V} (hu : ‖u.2‖ ≤ r') : clamp r u ∈ box V r r' :=
  ⟨abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, hu⟩

lemma clamp_eq {u : ℝ × V} (hu : |u.1| ≤ r) : clamp r u = u := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  ext
  · simp only [clamp, min_eq_right h2, max_eq_right h1]
  · rfl

/-- 截断后的映射，处处连续（在 `‖v‖ ≤ r'` 上）。 -/
def cstep (lam : ℝ) (rho : ℝ × V → ℝ) (U : ℝ × V → V) (r : ℝ) (u : ℝ × V) : ℝ × V :=
  (lam * u.1 + rho (clamp r u), U (clamp r u))

/-- **临界值的存在**（引理 8.1(a)）：任给 `‖v₀‖ ≤ r'`，存在 `|μ₀| ≤ r`，使轨道永远留在盒中。 -/
theorem exists_critical (h : FlowHyp lam rho U r r' δ) {v₀ : V} (hv₀ : ‖v₀‖ ≤ r') :
    ∃ μ₀ : ℝ, |μ₀| ≤ r ∧ ∀ k, (step lam rho U)^[k] (μ₀, v₀) ∈ box V r r' := by
  set G := cstep lam rho U r with hG
  -- 截断轨道的 `v` 分量总在球中
  have hv : ∀ (μ : ℝ) k, ‖(G^[k] (μ, v₀)).2‖ ≤ r' := by
    intro μ k
    cases k with
    | zero => simpa using hv₀
    | succ k =>
      induction k with
      | zero => simpa [hG, cstep] using h.U_maps _ (clamp_mem h.r_pos (u := (μ, v₀)) hv₀)
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact h.U_maps _ (clamp_mem h.r_pos ih)
  have hcont : ∀ k, Continuous fun μ : ℝ => G^[k] (μ, v₀) := by
    intro k
    induction k with
    | zero => simpa using (by fun_prop : Continuous fun μ : ℝ => (μ, v₀))
    | succ k ih =>
      have h1 : Continuous fun μ : ℝ => clamp r (G^[k] (μ, v₀)) := (continuous_clamp r).comp ih
      have h2 : ∀ μ, clamp r (G^[k] (μ, v₀)) ∈ box V r r' := fun μ =>
        clamp_mem h.r_pos (hv μ k)
      simp only [Function.iterate_succ_apply']
      exact ((continuous_const.mul (continuous_fst.comp ih)).add
        (h.rho_cont.comp_continuous h1 h2)).prodMk (h.U_cont.comp_continuous h1 h2)
  have hup : ∀ μ k, r ≤ (G^[k] (μ, v₀)).1 → r < (G^[k + 1] (μ, v₀)).1 := by
    intro μ k hk
    rw [Function.iterate_succ_apply']
    have h1 := (abs_le.1 (h.rho_bound _ (clamp_mem h.r_pos (hv μ k)))).1
    have h2 := mul_le_mul_of_nonneg_left hk h.lam_pos.le
    have h3 := h.gap
    show r < lam * (G^[k] (μ, v₀)).1 + rho (clamp r (G^[k] (μ, v₀)))
    linarith
  have hdn : ∀ μ k, (G^[k] (μ, v₀)).1 ≤ -r → (G^[k + 1] (μ, v₀)).1 < -r := by
    intro μ k hk
    rw [Function.iterate_succ_apply']
    have h1 := (abs_le.1 (h.rho_bound _ (clamp_mem h.r_pos (hv μ k)))).2
    have h2 := mul_le_mul_of_nonneg_left hk h.lam_pos.le
    have h3 := h.gap
    show lam * (G^[k] (μ, v₀)).1 + rho (clamp r (G^[k] (μ, v₀))) < -r
    linarith
  have hup' : ∀ μ k n, r < (G^[k] (μ, v₀)).1 → r < (G^[k + n] (μ, v₀)).1 := by
    intro μ k n hk
    induction n with
    | zero => exact hk
    | succ n ih => exact hup μ (k + n) ih.le
  have hdn' : ∀ μ k n, (G^[k] (μ, v₀)).1 < -r → (G^[k + n] (μ, v₀)).1 < -r := by
    intro μ k n hk
    induction n with
    | zero => exact hk
    | succ n ih => exact hdn μ (k + n) ih.le
  set Op : Set ℝ := ⋃ k, {μ | r < (G^[k] (μ, v₀)).1} with hOp
  set Om : Set ℝ := ⋃ k, {μ | (G^[k] (μ, v₀)).1 < -r} with hOm
  have hOpo : IsOpen Op := isOpen_iUnion fun k =>
    isOpen_lt continuous_const (continuous_fst.comp (hcont k))
  have hOmo : IsOpen Om := isOpen_iUnion fun k =>
    isOpen_lt (continuous_fst.comp (hcont k)) continuous_const
  -- 若每条轨道都离开，则 `[-r, r]` 不连通
  have hex : ∃ μ ∈ Icc (-r) r, μ ∉ Op ∧ μ ∉ Om := by
    by_contra hno
    push Not at hno
    have hcov : Icc (-r) r ⊆ Op ∪ Om := fun μ hμ => by
      by_cases h1 : μ ∈ Op
      · exact Or.inl h1
      · exact Or.inr (hno μ hμ h1)
    have hne1 : (Icc (-r) r ∩ Op).Nonempty :=
      ⟨r, ⟨by linarith [h.r_pos], le_rfl⟩, mem_iUnion.2 ⟨1, hup r 0 (by simp)⟩⟩
    have hne2 : (Icc (-r) r ∩ Om).Nonempty :=
      ⟨-r, ⟨le_rfl, by linarith [h.r_pos]⟩, mem_iUnion.2 ⟨1, hdn (-r) 0 (by simp)⟩⟩
    obtain ⟨μ, -, h1, h2⟩ := isPreconnected_Icc Op Om hOpo hOmo hcov hne1 hne2
    obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    have h3 := hup' μ k n hk
    have h4 := hdn' μ n k hn
    rw [add_comm n k] at h4
    linarith [h.r_pos]
  obtain ⟨μ₀, hμ₀, h1, h2⟩ := hex
  have hbd : ∀ k, |(G^[k] (μ₀, v₀)).1| ≤ r := fun k => abs_le.2
    ⟨not_lt.1 fun h3 => h2 (mem_iUnion.2 ⟨k, h3⟩), not_lt.1 fun h3 => h1 (mem_iUnion.2 ⟨k, h3⟩)⟩
  have heq : ∀ k, (step lam rho U)^[k] (μ₀, v₀) = G^[k] (μ₀, v₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hG, cstep, ← hG,
        clamp_eq (hbd k), step]
  exact ⟨μ₀, abs_le.2 hμ₀, fun k => by rw [heq]; exact ⟨hbd k, hv μ₀ k⟩⟩

/-- 唯一性与收缩的前提（[2] Lemma 6.1、6.4）。文中 `κ = 1 - ε`，`ρ = 1 + ε`。 -/
structure FlowLip (lam : ℝ) (rho : ℝ × V → ℝ) (U : ℝ × V → V) (r r' κ η ρ : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1
  ρ_gt : 1 < ρ
  gap : ρ + η ≤ lam
  U_lip : ∀ u ∈ box V r r', ∀ u' ∈ box V r r', ‖U u - U u'‖ ≤ κ * ‖u - u'‖
  rho_lip : ∀ u ∈ box V r r', ∀ u' ∈ box V r r', |rho u - rho u'| ≤ η * ‖u - u'‖

/-- **引理 8.1(b)**：两条留在盒中的轨道之差满足 `‖u_k - u_k'‖ ≤ κ^k ‖u_0 - u_0'‖`，且
`μ` 分量之差不超过其余分量之差。 -/
theorem contraction {κ η ρ : ℝ} (h : FlowLip lam rho U r r' κ η ρ) {u u' : ℝ × V}
    (hu : ∀ k, (step lam rho U)^[k] u ∈ box V r r')
    (hu' : ∀ k, (step lam rho U)^[k] u' ∈ box V r r') :
    (∀ k, |((step lam rho U)^[k] u).1 - ((step lam rho U)^[k] u').1| ≤
        ‖((step lam rho U)^[k] u).2 - ((step lam rho U)^[k] u').2‖) ∧
      ∀ k, ‖(step lam rho U)^[k] u - (step lam rho U)^[k] u'‖ ≤ κ ^ k * ‖u - u'‖ := by
  set a := fun k => (step lam rho U)^[k] u with ha
  set a' := fun k => (step lam rho U)^[k] u' with ha'
  have hs : ∀ k, a (k + 1) = step lam rho U (a k) := fun k => Function.iterate_succ_apply' _ _ _
  have hs' : ∀ k, a' (k + 1) = step lam rho U (a' k) := fun k => Function.iterate_succ_apply' _ _ _
  have hU : ∀ k, ‖(a (k + 1)).2 - (a' (k + 1)).2‖ ≤ κ * ‖a k - a' k‖ := fun k => by
    rw [hs, hs']; exact h.U_lip _ (hu k) _ (hu' k)
  -- 在锥中则增长
  have hcone : ∀ k, ‖(a k).2 - (a' k).2‖ ≤ |(a k).1 - (a' k).1| →
      ρ * |(a k).1 - (a' k).1| ≤ |(a (k + 1)).1 - (a' (k + 1)).1| := by
    intro k hk
    have hn : ‖a k - a' k‖ = |(a k).1 - (a' k).1| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]; exact max_eq_left hk
    have h1 := h.rho_lip _ (hu k) _ (hu' k)
    rw [show ‖(step lam rho U)^[k] u - (step lam rho U)^[k] u'‖ = _ from hn] at h1
    have h2 : (a (k + 1)).1 - (a' (k + 1)).1 =
        lam * ((a k).1 - (a' k).1) + (rho (a k) - rho (a' k)) := by
      rw [hs, hs', step, step]; ring
    have h3 : |lam * ((a k).1 - (a' k).1)| ≤
        |(a (k + 1)).1 - (a' (k + 1)).1| + |rho (a k) - rho (a' k)| := by
      have : lam * ((a k).1 - (a' k).1) =
          ((a (k + 1)).1 - (a' (k + 1)).1) - (rho (a k) - rho (a' k)) := by rw [h2]; ring
      rw [this]; exact abs_sub _ _
    have h4 : (ρ + η) * |(a k).1 - (a' k).1| ≤ |lam * ((a k).1 - (a' k).1)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h.gap.trans (le_abs_self _)) (abs_nonneg _)
    have h1' : |rho (a k) - rho (a' k)| ≤ η * |(a k).1 - (a' k).1| := h1
    linarith
  have hout : ∀ k, |(a k).1 - (a' k).1| ≤ ‖(a k).2 - (a' k).2‖ := by
    intro k
    by_contra hlt
    push Not at hlt
    have hpos : 0 < |(a k).1 - (a' k).1| := (norm_nonneg _).trans_lt hlt
    have hgrow : ∀ n, ρ ^ n * |(a k).1 - (a' k).1| ≤ |(a (k + n)).1 - (a' (k + n)).1| ∧
        ‖(a (k + n)).2 - (a' (k + n)).2‖ ≤ |(a (k + n)).1 - (a' (k + n)).1| := by
      intro n
      induction n with
      | zero => exact ⟨by simp, hlt.le⟩
      | succ n ih =>
        have h1 := hcone _ ih.2
        have hρ := h.ρ_gt
        refine ⟨?_, ?_⟩
        · calc ρ ^ (n + 1) * |(a k).1 - (a' k).1| = ρ * (ρ ^ n * |(a k).1 - (a' k).1|) := by ring
            _ ≤ ρ * |(a (k + n)).1 - (a' (k + n)).1| :=
                mul_le_mul_of_nonneg_left ih.1 (by linarith)
            _ ≤ _ := h1
        · have hn : ‖a (k + n) - a' (k + n)‖ = |(a (k + n)).1 - (a' (k + n)).1| := by
            rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
            exact max_eq_left ih.2
          have h2 := hU (k + n)
          rw [hn] at h2
          refine h2.trans (le_trans ?_ h1)
          exact mul_le_mul_of_nonneg_right (h.κ_le.trans hρ.le) (abs_nonneg _)
    have hbdd : ∀ n, ρ ^ n * |(a k).1 - (a' k).1| ≤ 2 * r := by
      intro n
      refine (hgrow n).1.trans ((abs_sub _ _).trans ?_)
      have h1 := (hu (k + n)).1
      have h2 := (hu' (k + n)).1
      have h1' : |(a (k + n)).1| ≤ r := h1
      have h2' : |(a' (k + n)).1| ≤ r := h2
      linarith
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h.ρ_gt).atTop_mul_const
      hpos).eventually_gt_atTop (2 * r) |>.exists
    exact absurd (hbdd n) (not_le.2 hn)
  refine ⟨hout, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : ‖a (k + 1) - a' (k + 1)‖ = ‖(a (k + 1)).2 - (a' (k + 1)).2‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_eq_right (hout (k + 1))
    calc ‖a (k + 1) - a' (k + 1)‖ ≤ κ * ‖a k - a' k‖ := hn ▸ hU k
      _ ≤ κ * (κ ^ k * ‖u - u'‖) := mul_le_mul_of_nonneg_left ih h.κ_nonneg
      _ = _ := by ring

/-- **临界值唯一**（引理 8.1(a)）。 -/
theorem critical_unique {κ η ρ : ℝ} (h : FlowLip lam rho U r r' κ η ρ) {v₀ : V} {μ₀ μ₀' : ℝ}
    (hu : ∀ k, (step lam rho U)^[k] (μ₀, v₀) ∈ box V r r')
    (hu' : ∀ k, (step lam rho U)^[k] (μ₀', v₀) ∈ box V r r') : μ₀ = μ₀' := by
  have := (contraction h hu hu').1 0
  simp only [Function.iterate_zero, id, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end CriticalOrbit

end ConformalPhi4
