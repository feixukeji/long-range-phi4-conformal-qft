import ConformalPhi4.Lemma143
import ConformalPhi4.PremiseArithmetic

/-! 将不自治流的抽象临界质量转到定理 F 的外部耦合坐标。 -/

namespace ConformalPhi4.BMS

open NonAuto

variable {𝓡 𝓦 : Type*} [NormedAddCommGroup 𝓡] [NormedSpace ℝ 𝓡]
  [NormedAddCommGroup 𝓦] [NormedSpace ℝ 𝓦]

/-- 从具体化后应证明的 `BK` 出发，临界质量可以统一取成外部耦合的函数。
状态的第一分量是相对于 `gbar` 的偏差。 -/
theorem exists_scaled_critical_trajectory
    {F : ℕ → FlowMap 𝓡 𝓦} {L ε K₀ CL cw ℓ gbar : ℝ}
    (hF : BK F L ε K₀ CL cw) (hL : (65536 : ℝ) ≤ L) (hs : SmallK L ε K₀ CL)
    (hℓ : 0 < ℓ) (hgbar : 1 / 32 * ε ^ (3 / 2 : ℝ) < gbar) :
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Set.Ioo g₁ g₂,
        let u := orb (fun k => (F k).f)
          (ℓ ^ ε * g - gbar, ℓ ^ ((3 + ε) / 2) * μc g, 0, 0)
        (∀ k, boxNorm ε cw (u k) ≤ 1 / 4) ∧
        (∀ k, |(u k).1| ≤ 1 / 16 * ε ^ (3 / 2 : ℝ)) ∧
        (∀ k, |(u k).2.1| ≤ CL * ε ^ (2 : ℝ)) := by
  let d := (1 / 32 : ℝ) * ε ^ (3 / 2 : ℝ)
  have hd : 0 < d := mul_pos (by norm_num) (Real.rpow_pos_of_pos hs.sm.pos _)
  obtain ⟨g₁, g₂, hg₁, hg₁₂, hI⟩ := Flow.FC.scaled_critical_interval (e := ε) hℓ hd hgbar
  have h := fun g hg => lemma_14_3_a hF hL hs (hI g hg).le
  classical
  let μ₀ : ℝ → ℝ := fun g => if hg : g ∈ Set.Ioo g₁ g₂ then (h g hg).choose else 0
  let μc : ℝ → ℝ := fun g => ℓ ^ (-((3 + ε) / 2)) * μ₀ g
  refine ⟨g₁, g₂, μc, hg₁, hg₁₂, fun g hg => ?_⟩
  have hsμ : ℓ ^ ((3 + ε) / 2) * μc g = (h g hg).choose := by
    dsimp [μc]
    rw [Real.rpow_neg hℓ.le ((3 + ε) / 2), ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hℓ _).ne', one_mul]
    exact dif_pos hg
  dsimp
  rw [hsμ]
  obtain ⟨hbox, hgk, hμk, -⟩ := (h g hg).choose_spec
  exact ⟨hbox, hgk, hμk⟩

end ConformalPhi4.BMS
