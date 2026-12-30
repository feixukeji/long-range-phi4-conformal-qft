/-
参数的选取：`κ₀ = C_L ε^{1/2}`，`c_P = C_L ε^{1/4}`，`R = c_L / ε`（附录 B 的 B5、B4、B11）时，对充分小的 `ε`
存在引理 15.6 与命题 15.5 所需的 `𝖬` 等，`a = ε^{1/5}`，`β = ε^{1/8}`，`δ₀ = ε^{1/10}`。
-/
import ConformalPhi4.Prop155
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Finset Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step Bulk

attribute [local irreducible] Dg

lemma ev_pow (C p : ℝ) (hp : 0 < p) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε ^ p ≤ 1 := by
  have h1 : Tendsto (fun ε : ℝ => C * ε ^ p) (𝓝[>] 0) (𝓝 (C * 0 ^ p)) :=
    ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul C
  rw [Real.zero_rpow hp.ne', mul_zero] at h1
  exact h1.eventually_le_const one_pos

/-- `C ε^{p+q} ≤ ε^p`。 -/
lemma ev_pow' (C p q : ℝ) (hq : 0 < q) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε ^ (p + q) ≤ ε ^ p := by
  filter_upwards [ev_pow C q hq, self_mem_nhdsWithin] with ε h1 h2
  have h0 : (0 : ℝ) < ε := h2
  rw [Real.rpow_add h0]
  have h3 := Real.rpow_pos_of_pos h0 p
  calc C * (ε ^ p * ε ^ q) = ε ^ p * (C * ε ^ q) := by ring
    _ ≤ ε ^ p * 1 := mul_le_mul_of_nonneg_left h1 h3.le
    _ = _ := mul_one _

/-- 三类小量之和的界。 -/
lemma ex_le {D C CL cL M ε : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hCL : 0 ≤ CL) (hcL : 0 < cL) (hM : 0 ≤ M)
    (h0 : 0 < ε) (h1 : ε ≤ 1) (h2 : ε ≤ cL / 2) :
    Ex D C (CL * ε ^ (1 / 4 : ℝ)) (ρR (cL / ε)) M ≤
      D * (Real.exp 4 * M) ^ 8 * (C * CL + 3 * (7 * 4 ^ 8 * (4 / cL))) * ε ^ (1 / 4 : ℝ) := by
  have h3 : ε ≤ ε ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
  have h4 : ρR (cL / ε) ≤ 7 * 4 ^ 8 * (4 / cL) * ε := by
    have h5 : 2 ≤ cL / ε := by rw [le_div_iff₀ h0]; linarith
    have h6 : cL / ε / 2 ≤ cL / ε - 1 := by linarith
    have h7 : 2 / (cL / ε - 1) ≤ 4 / cL * ε := by
      rw [div_le_iff₀ (by linarith)]
      have h8 : 4 / cL * ε * (cL / ε / 2) = 2 := by field_simp; norm_num
      calc (2 : ℝ) = 4 / cL * ε * (cL / ε / 2) := h8.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    unfold ρR
    calc _ ≤ 7 * 4 ^ 8 * (4 / cL * ε) := mul_le_mul_of_nonneg_left h7 (by norm_num)
      _ = _ := by ring
  have h5 : ρR (cL / ε) ≤ 7 * 4 ^ 8 * (4 / cL) * ε ^ (1 / 4 : ℝ) :=
    h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  unfold Ex
  calc _ ≤ D * (Real.exp 4 * M) ^ 8 * (C * (CL * ε ^ (1 / 4 : ℝ)) +
        3 * (7 * 4 ^ 8 * (4 / cL) * ε ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- **参数的存在性。** -/
theorem exists_params (L : ℕ) (CL cL C₁ : ℝ) (hCL : 0 ≤ CL) (hcL : 0 < cL) (hC₁ : 1 ≤ C₁)
    (m₁ : ℝ) (hm₁ : 0 ≤ m₁) : ∃ M₁ M ρ : ℝ, m₁ ≤ M₁ ∧ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 < cL / ε ∧
      SmallI2 L (CL * ε ^ (1 / 2 : ℝ)) (2 ^ Dg L) (CL * ε ^ (1 / 4 : ℝ)) (ρR (cL / ε)) M₁ M
        (ε ^ (1 / 5 : ℝ)) (ε ^ (1 / 8 : ℝ)) ∧
      SmallEnd L C₁ M₁ (ε ^ (1 / 8 : ℝ)) ρ ∧ 6 * ε ^ (1 / 8 : ℝ) ≤ ε ^ (1 / 10 : ℝ) := by
  have hD1 := one_le_Dg (L := L)
  generalize hD : ((Dg L : ℕ) : ℝ) = D at hD1
  have hC : (1 : ℝ) ≤ 2 ^ Dg L := one_le_pow₀ (by norm_num)
  generalize hC' : (2 : ℝ) ^ Dg L = C at hC
  obtain ⟨ρ, hρ⟩ : ∃ z, z = 32 * D := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ z, z = 8 * D * (Real.exp 4 * C) ^ 217 + ρ * 2 ^ (2 * Dg L) * C₁ + m₁ :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ z, z = Real.exp 4 * C * M₁ ^ 2 + 4 * (D * (Real.exp 4 * C) ^ 9) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hz1 : 0 ≤ 8 * D * (Real.exp 4 * C) ^ 217 := by positivity
  have hz2 : 0 ≤ ρ * 2 ^ (2 * Dg L) * C₁ :=
    mul_nonneg (mul_nonneg hρ0 (pow_nonneg (by norm_num) _)) (by linarith)
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; exact add_nonneg (add_nonneg hz1 hz2) hm₁
  have hM₁1 : 8 * D * (Real.exp 4 * C) ^ 217 ≤ M₁ := by
    rw [hM₁, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hz2 hm₁)
  have hM₁2 : ρ * 2 ^ (2 * Dg L) * C₁ ≤ M₁ := by
    rw [hM₁, add_right_comm]; exact le_add_of_nonneg_left (add_nonneg hz1 hm₁)
  have hM₁3 : m₁ ≤ M₁ := by rw [hM₁]; exact le_add_of_nonneg_left (add_nonneg hz1 hz2)
  clear hz1 hz2
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨K1, hK1⟩ : ∃ z, z = (D * M ^ 8 * CL + D * (D * ((Real.exp 4 * M) ^ 8 * C ^ 8 * CL)) +
    D * (Real.exp 4 * M) ^ 8 * (C * CL + 3 * (7 * 4 ^ 8 * (4 / cL)))) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ z, z = D * (Real.exp 4 * M₁ ^ 2) ^ 8 * (C * CL + 3 * (7 * 4 ^ 8 * (4 / cL))) := ⟨_, rfl⟩
  refine ⟨M₁, M, ρ, hM₁3, ?_⟩
  have e1 := ev_pow' (4 / 3 * K1) (1 / 5) (1 / 20) (by norm_num)
  have e2 := ev_pow' (4 * (1 + D)) (1 / 8) (3 / 40) (by norm_num)
  have e3 := ev_pow' (4 * K2) (1 / 8) (1 / 8) (by norm_num)
  have e4 := ev_pow D (1 / 5) (by norm_num)
  have e5 := ev_pow D (1 / 8) (by norm_num)
  have e6 := ev_pow 4 (1 / 8) (by norm_num)
  have e7 := ev_pow' 6 (1 / 10) (1 / 40) (by norm_num)
  have e8 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds one_pos)
  have e9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < cL / 2 := eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by positivity))
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and e9))))))))
  refine ⟨ε₁, hε₁, fun ε h0 hle => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hsub ⟨h0, hle⟩
  norm_num at a1 a2 a3 a7
  have hβ4 : ε ^ (1 / 8 : ℝ) ≤ 1 / 4 := by clear a1 a2 a3 a4 a5 a7 hM₁ hM₁1 hM₁2 hM₁3 hM hK1 hK2; linarith
  have hR : 2 < cL / ε := by rw [lt_div_iff₀ h0]; linarith
  have hhalf : ε ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h0 a8.le (by norm_num)
  have q := fun p : ℝ => Real.rpow_nonneg h0.le p
  have hρR : 0 ≤ ρR (cL / ε) := by
    have : 0 < cL / ε - 1 := by linarith
    unfold ρR; positivity
  have b1 := ex_le (D := D) (C := C) (by linarith) (by linarith) hCL hcL hM0 h0 a8.le a9.le
  have b2 := ex_le (D := D) (C := C) (by linarith) (by linarith) hCL hcL (sq_nonneg M₁) h0 a8.le a9.le
  rw [← hK2] at b2
  have hsum : D * M ^ 8 * (CL * ε ^ (1 / 2 : ℝ)) +
      D * (D * ((Real.exp 4 * M) ^ 8 * C ^ 8 * (CL * ε ^ (1 / 2 : ℝ)))) +
      Ex D C (CL * ε ^ (1 / 4 : ℝ)) (ρR (cL / ε)) M ≤ 3 / 4 * ε ^ (1 / 5 : ℝ) := by
    have h3 : D * M ^ 8 * (CL * ε ^ (1 / 2 : ℝ)) ≤ D * M ^ 8 * CL * ε ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hhalf (by positivity)
    have h4 : D * (D * ((Real.exp 4 * M) ^ 8 * C ^ 8 * (CL * ε ^ (1 / 2 : ℝ)))) ≤
        D * (D * ((Real.exp 4 * M) ^ 8 * C ^ 8 * CL)) * ε ^ (1 / 4 : ℝ) := by
      calc _ = D * (D * ((Real.exp 4 * M) ^ 8 * C ^ 8 * CL)) * ε ^ (1 / 2 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)
    have h5 : K1 * ε ^ (1 / 4 : ℝ) ≤ 3 / 4 * ε ^ (1 / 5 : ℝ) := by
      have a1' : 4 / 3 * K1 * ε ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 5 : ℝ) := by
        simpa only [one_div] using a1
      linarith
    calc _ ≤ K1 * ε ^ (1 / 4 : ℝ) := by rw [hK1]; linarith
      _ ≤ _ := h5
  have hsum2 : ε ^ (1 / 5 : ℝ) + D * ε ^ (1 / 5 : ℝ) +
      Ex D C (CL * ε ^ (1 / 4 : ℝ)) (ρR (cL / ε)) (M₁ ^ 2) ≤ ε ^ (1 / 8 : ℝ) / 2 := by
    have a2' : 4 * (1 + D) * ε ^ (1 / 5 : ℝ) ≤ ε ^ (1 / 8 : ℝ) := by simpa only [one_div] using a2
    have a3' : 4 * K2 * ε ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 8 : ℝ) := by simpa only [one_div] using a3
    linarith
  refine ⟨hR, ⟨⟨mul_nonneg hCL (q _), hC, mul_nonneg hCL (q _), hρR, q _,
    ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨hC₁, by rw [hD, hρ], ?_, q _, hβ4⟩, ?_⟩
  · rw [hD, hM]; exact le_add_of_nonneg_left (by positivity)
  · rw [hD]; exact hsum
  · rw [hD]; exact a4
  · rw [hD]; exact hM₁1
  · rw [hM]; exact le_add_of_nonneg_right (by positivity)
  · rw [hD]; exact hsum2
  · rw [hD]; exact a5
  · exact hM₁2
  · simpa only [one_div] using a7

end Flow

end ConformalPhi4
