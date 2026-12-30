/-
[1] Abdesselam, arXiv:1511.03180v3，猜想 1、2、4 的陈述。
本文件只有定义，没有证明；用途是把目标说精确，并让 Lean 检查它类型正确。
-/
import ConformalPhi4.Covariance
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory Filter Topology OnePoint
open scoped SchwartzMap ContDiff RealInnerProductSpace FourierTransform BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace ConformalPhi4

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 实值缓增分布 `𝒮'(ℝ^d)`，弱-* 拓扑。[1] 说明（Fernique）强拓扑与弱-* 拓扑给出同样的
Borel σ 代数与同样的弱收敛，所以这里取弱-* 拓扑。 -/
abbrev Field := WeakDual ℝ 𝓢(E, ℝ)

instance : MeasurableSpace (Field E) := borel _
instance : BorelSpace (Field E) := ⟨rfl⟩

variable {E}

/-- 弱收敛：对一切有界连续函数的积分收敛。 -/
def WeakLim {α : Type*} (ν : α → Measure (Field E)) (l : Filter α) (ν₀ : Measure (Field E)) : Prop :=
  ∀ G : Field E →ᵇ ℝ, Tendsto (fun a => ∫ φ, G φ ∂(ν a)) l (𝓝 (∫ φ, G φ ∂ν₀))

/-- 把实值 Schwartz 函数看成复值的。 -/
def toC (f : 𝓢(E, ℝ)) : 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM f

/-- 协方差的二次型 `C_{-∞}(f,f) = (2π)^{-d} ∫ |f̂(ξ)|² |ξ|^{-(d-2Δ)} dξ`，按 Mathlib 的
傅里叶约定 `𝓕 f (k) = ∫ f(x) e^{-2πi⟨x,k⟩}dx` 换元 `ξ = 2πk` 写出。 -/
def covForm (Δ : ℝ) (f : 𝓢(E, ℝ)) : ℝ :=
  ∫ k : E, ‖𝓕 (toC f) k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-(Module.finrank ℝ E - 2 * Δ))

/-- `μ` 是协方差为 `C_{-∞}` 的中心高斯测度。 -/
def IsFractionalGaussian (Δ : ℝ) (μ : Measure (Field E)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : 𝓢(E, ℝ),
    ∫ φ : Field E, Complex.exp (Complex.I * (φ f : ℂ)) ∂μ = Complex.exp (-(covForm Δ f : ℂ) / 2)

/-- 磨光函数 `ρ_UV`：光滑、紧支、`O(d)` 不变、积分为 1（不要求非负）。 -/
structure Mollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  toFun : E → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  compact : HasCompactSupport toFun
  invariant : ∀ (A : E ≃ₗᵢ[ℝ] E) x, toFun (A x) = toFun x
  integral_eq_one : ∫ x, toFun x = 1

/-- 红外截断 `ρ_IR`：光滑、紧支、非负、`O(d)` 不变、在原点附近为 1（不要求 `≤ 1`）。 -/
structure IRCutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  toFun : E → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  compact : HasCompactSupport toFun
  nonneg : ∀ x, 0 ≤ toFun x
  invariant : ∀ (A : E ≃ₗᵢ[ℝ] E) x, toFun (A x) = toFun x
  eq_one : ∀ᶠ x in 𝓝 (0 : E), toFun x = 1

/-- `y ↦ a^{-d} ρ((x - y)/a)`，作为试验函数；`a = L^r` 是紫外尺度。 -/
def Mollifier.shift (ρ : Mollifier E) (a : ℝ) (x : E) : E → ℝ :=
  fun y => a⁻¹ ^ Module.finrank ℝ E * ρ.toFun (a⁻¹ • (x - y))

lemma Mollifier.contDiff_shift (ρ : Mollifier E) (a : ℝ) (x : E) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ.shift a x) :=
  contDiff_const.mul (ρ.smooth.comp ((contDiff_const.sub contDiff_id).const_smul a⁻¹))

lemma Mollifier.hasCompactSupport_shift (ρ : Mollifier E) {a : ℝ} (ha : 0 < a) (x : E) :
    HasCompactSupport (ρ.shift a x) := by
  have h : HasCompactSupport (fun y => ρ.toFun (a⁻¹ • (x - y))) :=
    ρ.compact.comp_homeomorph ((Homeomorph.subLeft x).trans
      (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')))
  exact h.mul_left

/-- 磨光后的场 `(φ * ρ_a)(x)`。它对每个 `φ ∈ 𝒮'` 逐点有定义。 -/
def Mollifier.smear (ρ : Mollifier E) {a : ℝ} (ha : 0 < a) (φ : Field E) (x : E) : ℝ :=
  φ ((ρ.hasCompactSupport_shift ha x).toSchwartzMap (ρ.contDiff_shift a x))

/-- Wick 常数 `C_a(0) = E[(φ * ρ_a)(0)²]`。 -/
def Mollifier.wickConst (ρ : Mollifier E) (Δ : ℝ) {a : ℝ} (ha : 0 < a) : ℝ :=
  covForm Δ ((ρ.hasCompactSupport_shift ha 0).toSchwartzMap (ρ.contDiff_shift a 0))

def wick2 (c t : ℝ) : ℝ := t ^ 2 - c
def wick4 (c t : ℝ) : ℝ := t ^ 4 - 6 * c * t ^ 2 + 3 * c ^ 2

/-- [1] 的 (2)：相互作用 `∫ ρ_IR(x/b) { g :φ⁴: + m :φ²: }(x) dx`，紫外尺度 `a`，红外尺度 `b`。 -/
def action (Δ : ℝ) (ρ : Mollifier E) (χ : IRCutoff E) {a : ℝ} (ha : 0 < a) (b g m : ℝ)
    (φ : Field E) : ℝ :=
  ∫ x : E, χ.toFun (b⁻¹ • x) *
    (g * wick4 (ρ.wickConst Δ ha) (ρ.smear ha φ x) + m * wick2 (ρ.wickConst Δ ha) (ρ.smear ha φ x))

/-- `ν` 是 [1] 的截断测度 `ν_{r,s}`（`a = L^r`，`b = L^s`）：在高斯测度 `μ_{C_{-∞}}` 上乘密度
`e^{-V}` 并归一化，再取 `φ * ρ_a` 的分布。这个关系至多确定一个 `ν`。 -/
def IsCutoffMeasure (Δ : ℝ) (ρ : Mollifier E) (χ : IRCutoff E) {a : ℝ} (ha : 0 < a)
    (b g m : ℝ) (ν : Measure (Field E)) : Prop :=
  ∃ (μ : Measure (Field E)) (T : Field E → Field E),
    IsFractionalGaussian Δ μ ∧ Measurable T ∧
    (∀ φ f, T φ f = ∫ x, ρ.smear ha φ x * f x) ∧
    IsProbabilityMeasure ν ∧ ν = (μ.tilted fun φ => - action Δ ρ χ ha b g m φ).map T

/-- 平移、`O(d)` 与伸缩不变：一切有限维分布不变。 -/
structure IsScaleInvariantField (Δ : ℝ) (ν : Measure (Field E)) : Prop where
  transl : ∀ (c : E) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)), (∀ i x, g i x = f i (x - c)) →
    ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))
  rot : ∀ (A : E ≃ₗᵢ[ℝ] E) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)), (∀ i x, g i x = f i (A x)) →
    ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))
  scale : ∀ (r : ℝ) (_ : 0 < r) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)),
    (∀ i x, g i x = r ^ (Δ - Module.finrank ℝ E) * f i (r⁻¹ • x)) →
    ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))

/-- 非高斯：有一个检验函数 `f`，使 `φ(f)` 的分布不是一维高斯分布（均值任意，方差可为零）。 -/
def NonGaussian (ν : Measure (Field E)) : Prop :=
  ∃ f : 𝓢(E, ℝ), ∀ (m : ℝ) (v : NNReal),
    ν.map (fun φ : Field E => φ f) ≠ ProbabilityTheory.gaussianReal m v

/-- `ν` 是 [1] 的逐次极限 `lim_{r→-∞} lim_{s→∞} ν_{r,s}`，裸耦合 `g_r = L^{-r(d-4Δ)} g`，
`μ_r = L^{-r(d-2Δ)} m`。`χ` 任意，`L > 1` 任意。 -/
def IsIteratedLimit (Δ : ℝ) (ρ : Mollifier E) (χ : IRCutoff E) (L : ℝ) (hL : 1 < L) (g m : ℝ)
    (ν : Measure (Field E)) : Prop :=
  ∃ (ν₂ : ℤ → ℤ → Measure (Field E)) (ν₁ : ℤ → Measure (Field E)),
    (∀ r s, IsCutoffMeasure Δ ρ χ (zpow_pos (one_pos.trans hL) r) (L ^ s)
      (((L ^ r : ℝ)) ^ (-(Module.finrank ℝ E - 4 * Δ)) * g)
      (((L ^ r : ℝ)) ^ (-(Module.finrank ℝ E - 2 * Δ)) * m) (ν₂ r s)) ∧
    (∀ r, IsProbabilityMeasure (ν₁ r) ∧ WeakLim (ν₂ r) atTop (ν₁ r)) ∧
    IsProbabilityMeasure ν ∧ WeakLim ν₁ atBot ν

/-- **猜想 1** 对固定的 `ε`（`Δ = (3-ε)/4`）与固定的 `ρ_UV`：存在非空开区间 `I` 与 `μ_c`，使对
`g ∈ I`、一切 `ρ_IR`、一切 `L > 1`，逐次极限存在且等于 `ν`。 -/
def Conjecture1At (Δ : ℝ) (ρ : Mollifier E) (ν : Measure (Field E)) : Prop :=
  (∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Set.Ioo g₁ g₂, ∀ (χ : IRCutoff E)
    (L : ℝ) (hL : 1 < L), IsIteratedLimit Δ ρ χ L hL g (μc g) ν) ∧
  IsScaleInvariantField Δ ν ∧ NonGaussian ν

/-- 逐点关联 `S_n`：在互异点上连续、在 `(ℝ^d)^n` 上与试验函数之积可积，且给出 `ν` 的矩。
[1] 的“由逐点关联决定”还要求 `S_n` 在互异点上 `C^∞`；第 4 稿没有证出，所以这里只要求连续。 -/
structure HasPointwiseCorrelations (ν : Measure (Field E)) (S : ∀ n : ℕ, (Fin n → E) → ℝ) :
    Prop where
  cont : ∀ n, ContinuousOn (S n) (Conf (Fin n) E)
  integrable : ∀ n (f : Fin n → 𝓢(E, ℝ)), Integrable fun x : Fin n → E => (∏ i, f i (x i)) * S n x
  integrable_moment : ∀ n (f : Fin n → 𝓢(E, ℝ)), Integrable (fun φ : Field E => ∏ i, φ (f i)) ν
  moment : ∀ n (f : Fin n → 𝓢(E, ℝ)),
    ∫ φ : Field E, ∏ i, φ (f i) ∂ν = ∫ x : Fin n → E, (∏ i, f i (x i)) * S n x

/-- 由矩决定（[1] 的 DC）：矩相同的概率测度只有 `ν` 自己。 -/
def MomentDetermined (ν : Measure (Field E)) : Prop :=
  ∀ ν' : Measure (Field E), IsProbabilityMeasure ν' →
    (∀ n (f : Fin n → 𝓢(E, ℝ)), Integrable (fun φ : Field E => ∏ i, φ (f i)) ν' ∧
      ∫ φ : Field E, ∏ i, φ (f i) ∂ν' = ∫ φ : Field E, ∏ i, φ (f i) ∂ν) → ν' = ν

/-- **猜想 4** 的结论 [1, (3)]：一切 `n`、一切 Möbius 变换、一切互异且像有限的点。 -/
def GloballyConformal (Δ : ℝ) (S : ∀ n : ℕ, (Fin n → E) → ℝ) : Prop :=
  ∀ n, ∀ f ∈ Mobius E, ∀ x y : Fin n → E, Function.Injective x →
    (∀ i, f (x i) = (y i : OnePoint E)) →
    S n x = (∏ i, absJac f (x i) ^ (Δ / Module.finrank ℝ E)) * S n y

/-- 三维空间。 -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- **目标定理的陈述**（定理 D、E、F 合起来的内容，`ε` 的上界依赖 `ρ_UV`）。
`ν` 是只依赖 `ε` 的一族测度，所以极限与 `g`、`L`、`ρ_IR`、`ρ_UV` 都无关。 -/
def MainStatement : Prop :=
  ∃ (ν : ℝ → Measure (Field R3)) (S : ℝ → ∀ n : ℕ, (Fin n → R3) → ℝ),
    ∀ ρ : Mollifier R3, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      Conjecture1At ((3 - ε) / 4) ρ (ν ε) ∧
      HasPointwiseCorrelations (ν ε) (S ε) ∧ MomentDetermined (ν ε) ∧
      GloballyConformal ((3 - ε) / 4) (S ε)

end

end ConformalPhi4
