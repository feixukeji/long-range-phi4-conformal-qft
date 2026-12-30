import ConformalPhi4.TheoremDStatement

/-! 定理 D 的点关联部分。量词与 TheoremDWardFamily 相同，另要求核不恒为零（零核的极限是退化高斯场）。 -/
open MeasureTheory Set
namespace ConformalPhi4.Flow.FC
noncomputable section

/-- 删去自身后的最小距离。仅在至少有两个点时使用。 -/
def neighborDistance {n : ℕ} (hn : 2 ≤ n) (x : Fin n → R3) (i : Fin n) : ℝ :=
  (Finset.univ.erase i).inf' (by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega) (fun j => ‖x i - x j‖)

/-- 定理 1.1 的界，常数可依赖于 n，不能依赖于构型。 -/
def NearestNeighborBound (Δ : ℝ) (S : ∀ n : ℕ, (Fin n → R3) → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Conf (Fin n) R3,
    |S n x| ≤ C * ∏ i, neighborDistance hn x i ^ (-Δ)

/-- 区间内的共同极限同时满足 Ward 恒等式、场不变性、非高斯性、
矩确定性、点关联界和全局共形协变性。 -/
def TheoremDPointFamily : Prop :=
  ∀ D : DCutoff, (∃ x, D.g x ≠ 0) → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
      let Δ := (3 - ε) / 4
      ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Measure (Field R3)),
        0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
        (∀ g₀ ∈ Ioo g₁ g₂, D.IsLimit Δ g₀ (μc g₀) L ν) ∧
        DScale Δ ν ∧ DExpWard Δ ν ∧ IsScaleInvariantField Δ ν ∧ NonGaussian ν ∧
        MomentDetermined ν ∧ ∃ S, HasPointwiseCorrelations ν S ∧
          GloballyConformal Δ S ∧ NearestNeighborBound Δ S

end
end ConformalPhi4.Flow.FC
