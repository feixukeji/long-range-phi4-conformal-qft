/- An intermediate implication from the truncated Ward identities.
   Theorem 1.1 is `ConformalPhi4.main` in MainTheorem.lean. -/
import ConformalPhi4.WardLimit
import ConformalPhi4.Determined
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open MeasureTheory Filter Topology Set
open scoped SchwartzMap ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 有截断时的 Ward 恒等式 (12.1) 与各项的界，对一个 `b` 与一个试验函数 `f`（`g = δ*_{ξ_b} f`）。
  * `T N m x`：`Λ³ E^T_{N,m}[e^{φ_Λ(f)}; 𝒪(Λx)]`，`Λ = L^N`；
  * `Cx`、`Ix`：(12.1) 的 `C_ξ`、`I_ξ`；`W`：(12.1) 的左边。
字段 `decay` 是命题 12.6 加引理 11.3(b)；`Cx_small` 是引理 12.3；`Ix_small` 是引理 12.2；
`lim_m`、`lim_N` 是定理 10.1 与推论 10.2 的指数矩收敛。 -/
structure TruncatedWard (ν : Measure (Field E)) (b : E) (f g : 𝓢(E, ℝ)) where
  T : ℕ → ℕ → E → ℝ
  Cx : ℕ → ℕ → ℝ
  Ix : ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  W' : ℕ → ℝ
  C : ℝ
  q : ℝ
  p : ℝ
  C_nonneg : 0 ≤ C
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  p_gt : (Module.finrank ℝ E : ℝ) + 1 < p
  identity : ∀ N m, W N m = (∫ x, (2 * ⟪b, x⟫) * T N m x) + Cx N m + Ix N m
  decay : ∀ N m x, |T N m x| ≤ C * q ^ N * (1 + ‖x‖) ^ (-p)
  Cx_small : ∀ η > 0, ∃ N₀, ∀ N ≥ N₀, ∀ m, |Cx N m| ≤ η
  Ix_small : ∀ η > 0, ∃ m₀, ∀ m ≥ m₀, ∀ N, |Ix N m| ≤ η
  lim_m : ∀ N, Tendsto (W N) atTop (𝓝 (W' N))
  lim_N : Tendsto W' atTop (𝓝
    ((∫ φ : Field E, φ g * Real.exp (φ f) ∂ν) / ∫ φ : Field E, Real.exp (φ f) ∂ν))

/-- **定理 12.7** 的最后一步：指数形式的特殊共形 Ward 恒等式。 -/
theorem TruncatedWard.ward {ν : Measure (Field E)} [IsProbabilityMeasure ν] {b : E}
    {f g : 𝓢(E, ℝ)} (h : TruncatedWard ν b f g)
    (hexp : Integrable (fun φ : Field E => Real.exp (φ f)) ν) :
    ∫ φ : Field E, φ g * Real.exp (φ f) ∂ν = 0 := by
  have hσ : ∀ x : E, |2 * ⟪b, x⟫| ≤ 2 * ‖b‖ * (1 + ‖x‖) := by
    intro x
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := abs_real_inner_le_norm b x
    nlinarith [norm_nonneg b]
  have key := ward_of_decay volume (B := 2 * ‖b‖) (by positivity) hσ h.p_gt h.C_nonneg h.q_nonneg
    h.q_lt_one h.decay h.identity h.Cx_small h.Ix_small h.lim_m h.lim_N
  have hpos : 0 < ∫ φ : Field E, Real.exp (φ f) ∂ν := integral_exp_pos hexp
  exact (div_eq_zero_iff.1 key).resolve_right hpos.ne'

/-- Data for the Ward argument at fixed ε and mollifier ρ. -/
structure Phi4Inputs (Δ : ℝ) (ρ : Mollifier R3) (ν : Measure (Field R3))
    (S : ∀ n : ℕ, (Fin n → R3) → ℝ) : Prop where
  /-- 定理 E、F：[1] 的逐次极限存在且等于 `ν`；推论 12.5：标度不变；命题 13.3：非高斯。 -/
  conj1 : Conjecture1At Δ ρ ν
  /-- 命题 13.1：逐点关联。 -/
  corr : HasPointwiseCorrelations ν S
  /-- 定理 D 第 3 条：指数矩有限。`ν` 由矩决定由此推出（`Determined.momentDetermined`）。 -/
  exp_int : ∀ f : 𝓢(R3, ℝ), HasCompactSupport f →
    Integrable (fun φ : Field R3 => Real.exp (φ f)) ν
  /-- §12：有截断的 Ward 恒等式与各项的界。 -/
  ward : ∀ (b : R3) (f g : 𝓢(R3, ℝ)), HasCompactSupport f →
    (∀ x, g x = deltaStar Δ b f x) → Nonempty (TruncatedWard ν b f g)

/-- 一个红外截断函数，只用来说明 `IRCutoff` 非空。 -/
noncomputable def irCutoff : IRCutoff R3 where
  toFun x := Real.smoothTransition (2 - ‖x‖ ^ 2)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  compact := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  nonneg _ := Real.smoothTransition.nonneg _
  invariant A x := by rw [A.norm_map]
  eq_one := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : R3)) one_pos)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

/-- 猜想 1 的极限按定义是概率测度。 -/
theorem Conjecture1At.prob {Δ : ℝ} {ρ : Mollifier R3} {ν : Measure (Field R3)} (h : Conjecture1At Δ ρ ν) :
    IsProbabilityMeasure ν := by
  obtain ⟨⟨g₁, g₂, μc, -, h12, hlim⟩, -, -⟩ := h
  obtain ⟨-, -, -, -, h1, -⟩ := hlim ((g₁ + g₂) / 2) ⟨by linarith, by linarith⟩ irCutoff 2 one_lt_two
  exact h1

theorem Phi4Inputs.globallyConformal {Δ : ℝ} {ρ : Mollifier R3} {ν : Measure (Field R3)}
    {S : ∀ n : ℕ, (Fin n → R3) → ℝ} (h : Phi4Inputs Δ ρ ν S) : GloballyConformal Δ S := by
  have := h.conj1.prob
  have h1 : ExpWardData Δ ν S := ⟨h.corr, h.conj1.2.1, h.exp_int, fun b f g hf hg => by
    obtain ⟨w⟩ := h.ward b f g hf hg
    exact w.ward (h.exp_int f hf)⟩
  exact h1.scalingLimitData.globallyConformal (by simp)

/-- **条件定理**：若有只依赖 `ε` 的 `ν_ε, S_ε`，对每个磨光函数 `ρ` 在 `0 < ε ≤ ε₀(ρ)` 时满足
`Phi4Inputs`，则 `MainStatement` 成立。 -/
theorem mainStatement_of_inputs (ν : ℝ → Measure (Field R3))
    (S : ℝ → ∀ n : ℕ, (Fin n → R3) → ℝ)
    (h : ∀ ρ : Mollifier R3, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      Phi4Inputs ((3 - ε) / 4) ρ (ν ε) (S ε)) : MainStatement := by
  refine ⟨ν, S, fun ρ => ?_⟩
  obtain ⟨ε₀, h0, h1⟩ := h ρ
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  have := (h1 ε hε).conj1.prob
  exact ⟨(h1 ε hε).conj1, (h1 ε hε).corr, Determined.momentDetermined (h1 ε hε).exp_int,
    (h1 ε hε).globallyConformal⟩

end ConformalPhi4
