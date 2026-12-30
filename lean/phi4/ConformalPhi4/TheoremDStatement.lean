import ConformalPhi4.MeasureLevel
import ConformalPhi4.Cov141
import ConformalPhi4.WardCut

/-! 第五稿 §8.1、§10、§12 的定理 D（截至特殊共形 Ward 恒等式）。 -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff SchwartzMap

namespace ConformalPhi4.Flow.FC

noncomputable section

/-- §8.1 的白噪声核 𝗀，未固定积分归一化。 -/
structure DCutoff where
  g : R3 → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g
  nonneg : ∀ x, 0 ≤ g x
  radial : ∀ (A : R3 ≃ₗᵢ[ℝ] R3) x, g (A x) = g x
  support : ∀ x, 1 / 2 < ‖x‖ → g x = 0

namespace DCutoff

variable (D : DCutoff)

/-- 卷积 𝗀 ∗ 𝗀。 -/
def u (x : R3) : ℝ := ∫ y, D.g y * D.g (x - y)

/-- 协方差 P_{s,t}，幂次为 2Δ-1。 -/
def P (Δ s t : ℝ) : R3 → ℝ := Cov141.PU (2 * Δ) D.u s t

/-- 裸坐标环面边长。q 从零起编号，实际最短向量长为 (q+3)L^M。 -/
def side (L M q : ℕ) : ℝ := ((q : ℝ) + 3) * (L : ℝ) ^ M

def shift (a : ℝ) (z : Fin 3 → ℤ) : R3 := a • WithLp.toLp 2 (fun i => (z i : ℝ))

def cell (a : ℝ) : Set R3 := {x | ∀ i, x i ∈ Ico (-(a / 2)) (a / 2)}

def eval (φ : Sm) (x : R3) : ℝ := (φ : E3 → ℝ) (WithLp.ofLp x)

/-- 周期光滑场的中心高斯律。协方差为 P_{L^{-M},1} 的周期化。 -/
def Gaussian (Δ : ℝ) (L M q : ℕ) (γ : Measure Sm) : Prop :=
  IsProbabilityMeasure γ ∧
  IsGaussianProcess (fun x φ => eval φ x) γ ∧
  (∀ x, ∫ φ, eval φ x ∂γ = 0) ∧
  (∀ x y, ∫ φ, eval φ x * eval φ y ∂γ =
    ∑' z : Fin 3 → ℤ, D.P Δ ((L : ℝ) ^ M)⁻¹ 1 (x - y + shift (side L M q) z)) ∧
  (∀ᵐ φ ∂γ, ∀ x z, eval φ (x + shift (side L M q) z) = eval φ x)

/-- Wick 常数用 C(0)，不随红外截断改变。 -/
def V (Δ g₀ μ₀ a : ℝ) (φ : Sm) : ℝ :=
  let c := D.P Δ 0 1 0
  ∫ x in cell a, g₀ * wick4 c (eval φ x) + μ₀ * wick2 c (eval φ x)

/-- §8.1 的 ν_{N,N+m,G}。先按裸作用量倾斜，再取周期延拓的重标度场的分布。 -/
def IsCut (Δ g₀ μ₀ : ℝ) (L N m q : ℕ) (ν : Measure (Field R3)) : Prop :=
  let a := side L (N + m) q
  let Λ := (L : ℝ) ^ N
  ∃ (γ : Measure Sm) (T : Sm → Field R3),
    D.Gaussian Δ L (N + m) q γ ∧ Measurable T ∧
    (∀ᵐ φ ∂γ, ∀ f : 𝓢(R3, ℝ), T φ f = ∫ x, Λ ^ Δ * eval φ (Λ • x) * f x) ∧
    Integrable (fun φ => Real.exp (-D.V Δ g₀ μ₀ a φ)) γ ∧
    IsProbabilityMeasure ν ∧ ν = (γ.tilted fun φ => -D.V Δ g₀ μ₀ a φ).map T

/-- 先 q → ∞，再 N、m 独立趋于无穷。两级都对全部有界连续函数测试。 -/
def IsLimit (Δ g₀ μ₀ : ℝ) (L : ℕ) (ν : Measure (Field R3)) : Prop :=
  ∃ (cut : ℕ → ℕ → ℕ → Measure (Field R3)) (vol : ℕ → ℕ → Measure (Field R3)),
    (∀ N m q, D.IsCut Δ g₀ μ₀ L N m q (cut N m q)) ∧
    (∀ N m, IsProbabilityMeasure (vol N m) ∧ WeakLim (cut N m) atTop (vol N m)) ∧
    IsProbabilityMeasure ν ∧ WeakLim (Function.uncurry vol) (atTop : Filter (ℕ × ℕ)) ν

end DCutoff

/-- 推论 12.5 的伸缩不变性，在全部 Schwartz 函数的有限维分布上表述。 -/
def DScale (Δ : ℝ) (ν : Measure (Field R3)) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (n : ℕ) (f g : Fin n → 𝓢(R3, ℝ)),
    (∀ i x, g i x = r ^ (Δ - 3) * f i (r⁻¹ • x)) →
    ν.map (fun φ i => φ (g i)) = ν.map (fun φ i => φ (f i))

/-- 推论 10.2 与定理 12.7。 -/
def DExpWard (Δ : ℝ) (ν : Measure (Field R3)) : Prop :=
  (∀ f : 𝓢(R3, ℝ), HasCompactSupport f → Integrable (fun φ => Real.exp (φ f)) ν) ∧
  ∀ (b : R3) (f g : 𝓢(R3, ℝ)), HasCompactSupport f → (∀ x, g x = deltaStar Δ b f x) →
    ∫ φ, φ g * Real.exp (φ f) ∂ν = 0

/-- 对每个截断、每个充分大的奇数 L、每个充分小的 ε，区间内各裸耦合有共同的 ν。 -/
def TheoremDWardFamily : Prop :=
  ∀ D : DCutoff, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
      let Δ := (3 - ε) / 4
      ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Measure (Field R3)),
        0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
        (∀ g₀ ∈ Ioo g₁ g₂, D.IsLimit Δ g₀ (μc g₀) L ν) ∧
        DScale Δ ν ∧ DExpWard Δ ν

end

end ConformalPhi4.Flow.FC
