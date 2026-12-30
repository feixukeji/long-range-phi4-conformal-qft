import ConformalPhi4.TheoremDStatement

/-! §8 和 §10.4。先去掉空间截断，再取任意正实紫外长度列。 -/
open MeasureTheory Set Filter Topology
namespace ConformalPhi4.Flow.FC
noncomputable section
namespace UV

abbrev Law := Measure (Field R3)

def Cut (Δ : ℝ) (ρ : Mollifier R3) (χ : IRCutoff R3) (g m : ℝ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (ν : Law) : Prop :=
  IsCutoffMeasure Δ ρ χ ha b (a ^ (-(3 - 4 * Δ)) * g) (a ^ (-(3 - 2 * Δ)) * m) ν

/-- 定理 F 在一个正长度上的全部结论。 -/
def IR (Δ : ℝ) (ρ : Mollifier R3) (g m : ℝ) {a : ℝ} (ha : 0 < a) (π : Law) : Prop :=
  IsProbabilityMeasure π ∧
  ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop →
    (∃ ν : ℕ → Law, ∀ n, Cut Δ ρ χ g m ha (b n) (ν n)) ∧
    ∀ ν : ℕ → Law, (∀ n, Cut Δ ρ χ g m ha (b n) (ν n)) → WeakLim ν atTop π

/-- 不要求紫外长度单调，也不限定其相邻项的比值。 -/
def AtCoupling (Δ : ℝ) (ρ : Mollifier R3) (g m : ℝ) (ν : Law) : Prop :=
  (∀ (a : ℝ) (ha : 0 < a), ∃ π, IR Δ ρ g m ha π) ∧ IsProbabilityMeasure ν ∧
  ∀ a : ℕ → ℝ, ∀ ha : ∀ n, 0 < a n, Tendsto a atTop (𝓝 0) →
    ∀ π : ℕ → Law, (∀ n, IR Δ ρ g m (ha n) (π n)) → WeakLim π atTop ν

def Window (Δ : ℝ) (ρ : Mollifier R3) (ν : Law) : Prop :=
  ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
    ∀ g ∈ Ioo g₁ g₂, AtCoupling Δ ρ g (μc g) ν

/-- 参考模型在一个开区间上的共同极限。 -/
def Reference (D : DCutoff) (L : ℕ) (Δ : ℝ) (ν : Law) : Prop :=
  IsProbabilityMeasure ν ∧ DScale Δ ν ∧ DExpWard Δ ν ∧
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, D.IsLimit Δ g (μc g) L ν

/-- 把参考核的振幅乘以 t。所需归一化依赖于 Δ。 -/
def bump (D : DCutoff) (t : ℝ) (ht : 0 < t) : DCutoff where
  g x := t * D.g x
  smooth := contDiff_const.mul D.smooth
  nonneg x := mul_nonneg ht.le (D.nonneg x)
  radial A x := by rw [D.radial]
  support x hx := by rw [D.support x hx,mul_zero]

def amplify (t : ℝ) (ν : Law) : Law := ν.map fun φ => t • φ

end UV
end
end ConformalPhi4.Flow.FC
