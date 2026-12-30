/-
引理 15.7 的参数：`θ = 2^35 K₀ λ`（`λ = C L^{-Δ}`，`K₀` 与 `L` 无关，所以 `L` 大时 `θ ≤ L^{-(Δ-η)}`），
`𝖬` 与 `τ` 依赖 `L`、`θ`，`ν = 32 β / θ`，`ε` 最后取小。

用法：`Δ = (3-ε)/4` 依赖 `ε`，而这里 `λ`、`θ` 先于 `ε` 固定。`EstT.scale` 对 `λ` 单调，所以先取 `ε₁`，令
`λ = C L^{-(3-ε₁)/4}`；对 `ε ≤ ε₁` 前提都成立，`θ` 只比 `L^{-(Δ-η)}` 多一个 `L^{ε₁/4}`。
-/
import ConformalPhi4.Eps155
import ConformalPhi4.Lemma157

open Finset Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step Bulk

attribute [local irreducible] Dg

/-- **引理 15.7 的参数的存在性。** -/
theorem exists_params' (L : ℕ) (CL cL C₁ K₀ lam θ : ℝ) (hCL : 0 ≤ CL) (hcL : 0 < cL) (hC₁ : 1 ≤ C₁)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hlam : 2 ^ 35 * K₀ * lam ≤ θ) :
    ∃ M₁ M ρ τ Cp : ℝ, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 < cL / ε ∧
      SmallI2 L (CL * ε ^ (1 / 2 : ℝ)) (2 ^ Dg L) (CL * ε ^ (1 / 4 : ℝ)) (ρR (cL / ε)) M₁ M
        (ε ^ (1 / 5 : ℝ)) (ε ^ (1 / 8 : ℝ)) ∧
      SmallEnd L C₁ M₁ (ε ^ (1 / 8 : ℝ)) ρ ∧ 6 * ε ^ (1 / 8 : ℝ) ≤ ε ^ (1 / 10 : ℝ) ∧
      SmallIns L (cL / ε) lam K₀ M₁ (ε ^ (1 / 8 : ℝ)) θ Cp τ (32 * ε ^ (1 / 8 : ℝ) / θ) := by
  have hD1 := one_le_Dg (L := L)
  obtain ⟨M₁, M, ρ, hm, ε₁, hε₁, hpar⟩ := exists_params L CL cL C₁ hCL hcL hC₁
    ((Real.exp 4 * 2 ^ Dg L) ^ 217 * (4 / θ)) (by positivity)
  have hC : (1 : ℝ) ≤ 2 ^ Dg L := one_le_pow₀ (by norm_num)
  have hB1 : 1 ≤ Real.exp 4 * 2 ^ Dg L := by
    have h3 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h3 hC zero_le_one (by linarith)
  have hM₁θ : θw (2 ^ Dg L) M₁ ≤ θ / 4 := by
    have h1 : 1 ≤ (Real.exp 4 * 2 ^ Dg L) ^ 217 := one_le_pow₀ hB1
    have h2 : 0 < (Real.exp 4 * 2 ^ Dg L) ^ 217 := by linarith
    have h3 : 0 < M₁ := lt_of_lt_of_le (mul_pos h2 (by positivity)) hm
    unfold θw
    rw [div_le_iff₀ h3]
    calc (Real.exp 4 * 2 ^ Dg L) ^ 217 = θ / 4 * ((Real.exp 4 * 2 ^ Dg L) ^ 217 * (4 / θ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  clear hm
  have hE0 : 1 ≤ (Real.exp 4 * 2 ^ Dg L) ^ 8 := one_le_pow₀ hB1
  generalize hE : (Real.exp 4 * 2 ^ Dg L) ^ 8 = E at hE0
  generalize hD : ((Dg L : ℕ) : ℝ) = D at hD1
  obtain ⟨τ, hτ⟩ : ∃ z, z = 16 * E / θ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : 1 ≤ τ := by rw [hτ, le_div_iff₀ hθ]; linarith
  obtain ⟨A, hA⟩ : ∃ z, z = D * ((1 + τ) + E * (32 / θ)) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ z, z = 2 ^ 16 * (8 ^ 8 * (32 * D)) * (8 / θ) := ⟨_, rfl⟩
  obtain ⟨A'', hA''⟩ : ∃ z, z = 2 ^ 16 * (2 ^ 8 * (7 * 4 ^ 8 * (2 / cL))) * (8 / θ) := ⟨_, rfl⟩
  have e1 := ev_pow A (1 / 8) (by norm_num)
  have e2 := ev_pow A' (1 / 8) (by norm_num)
  have e3 := ev_pow A'' 1 (by norm_num)
  have e4 := ev_pow (16 * D) (1 / 8) (by norm_num)
  obtain ⟨ε₂, hε₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨M₁, M, ρ, τ, 1 + E, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hle => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := hpar ε h0 (hle.trans (min_le_left _ _))
  obtain ⟨a1, a2, a3, a4⟩ := hsub ⟨h0, hle.trans (min_le_right _ _)⟩
  rw [Real.rpow_one] at a3
  have hβ : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos h0 _
  generalize ε ^ (1 / 8 : ℝ) = β at *
  have hν : 0 < 32 * β / θ := by positivity
  refine ⟨p1, p2, p3, p4, hτ0, hν, hθ, hθ1, hβ.le, ?_, ?_, ?_, ?_, by linarith⟩
  · rw [hE, hD]
    calc D * ((1 + τ) * β + E * (32 * β / θ)) = A * β := by rw [hA]; ring
      _ ≤ 1 := a1
  · rw [hD]; exact a4
  · have h1 : ((1 + τ) * β + E * (32 * β / θ)) / (τ * (32 * β / θ)) ≤ θ / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : θ / 8 * (τ * (32 * β / θ)) = 2 * τ * β + 2 * τ * β := by field_simp; ring
      have h3 : E * (32 * β / θ) = 2 * τ * β := by rw [hτ]; field_simp; ring
      rw [h2, h3]
      have : (1 + τ) * β ≤ 2 * τ * β := mul_le_mul_of_nonneg_right (by linarith) hβ.le
      linarith
    have h2 : 2 ^ 33 * K₀ * lam ≤ θ / 4 := by linarith
    have h3 : 2 ^ 16 * (2 ^ 8 * (7 * 4 ^ 8 * (2 / (cL / ε)))) ≤ θ / 8 := by
      calc _ = A'' * ε * (θ / 8) := by rw [hA'']; field_simp
        _ ≤ 1 * (θ / 8) := mul_le_mul_of_nonneg_right a3 (by positivity)
        _ = _ := one_mul _
    have h4 : 2 ^ 16 * (8 ^ 8 * (32 * D * β)) ≤ θ / 8 := by
      calc _ = A' * β * (θ / 8) := by rw [hA']; field_simp
        _ ≤ 1 * (θ / 8) := mul_le_mul_of_nonneg_right a2 (by positivity)
        _ = _ := one_mul _
    rw [hE, θc, hD]
    clear hA hA' hA'' a1 a2 a3 a4 hτ
    linarith
  · rw [hE, div_le_iff₀ hν]
    have h2 : β ≤ 32 * β / θ := by
      rw [le_div_iff₀ hθ]; nlinarith
    calc 1 * β + E * (32 * β / θ) ≤ 32 * β / θ + E * (32 * β / θ) := by linarith
      _ = _ := by ring

/-- `L` 充分大时 `2^35 K₀ (C L^{-Δ}) ≤ L^{-(Δ-η)} < 1`，即收缩因子可取 `θ = L^{-(Δ-η)}`。 -/
lemma theta_large {K₀ C Δ η : ℝ} (hη : 0 < η) (hΔ : η < Δ) :
    ∀ᶠ L : ℕ in atTop, 2 ^ 35 * K₀ * (C * (L : ℝ) ^ (-Δ)) ≤ (L : ℝ) ^ (-(Δ - η)) ∧
      (L : ℝ) ^ (-(Δ - η)) < 1 := by
  have h1 : Tendsto (fun L : ℕ => (L : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (2 ^ 35 * K₀ * C), eventually_gt_atTop 1] with L h2 h3
  have h4 : (1 : ℝ) < L := by exact_mod_cast h3
  have h5 : (0 : ℝ) < L := by linarith
  constructor
  · have h6 : (L : ℝ) ^ (-(Δ - η)) = (L : ℝ) ^ η * (L : ℝ) ^ (-Δ) := by
      rw [← Real.rpow_add h5]; congr 1; ring
    rw [h6]
    calc _ = 2 ^ 35 * K₀ * C * (L : ℝ) ^ (-Δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h5.le _)
  · exact Real.rpow_lt_one_of_one_lt_of_neg h4 (by linarith)

end Flow

end ConformalPhi4
