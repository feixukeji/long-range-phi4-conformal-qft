/-
引理 8.1 的最终形式：由《核实报告》附录 B 的 B13、B14 推出。

`L ≥ 2^16`；`K₀, C_L` 任意给定；存在 `ε₀ > 0`，对 `0 < ε ≤ ε₀` 与满足 `B1314` 的一步映射，临界值 `μ_c` 存在唯一，
轨道之差按 `(1 - ε)^k` 衰减。`δ = η = 1/64`。
-/
import ConformalPhi4.BMSFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace BMS

variable {𝓡 𝓦 : Type*} [NormedAddCommGroup 𝓡] [NormedSpace ℝ 𝓡] [NormedAddCommGroup 𝓦]
  [NormedSpace ℝ 𝓦]

/-- 盒范数 (6.11)，`δ = η = 1/64`。`𝓡` 的范数是 `|||R||| = max(ε²‖R‖_{h,G,A}, |R|_{h*,A})`。 -/
noncomputable def boxNorm (ε cw : ℝ) (u : State 𝓡 𝓦) : ℝ :=
  nrm (ε ^ (3 / 2 : ℝ)) (ε ^ (2 - 1 / 64 : ℝ)) (ε ^ (11 / 4 - 1 / 64 : ℝ)) cw u

/-- 附录 B 的 B13、B14（取实值的部分）。 -/
structure B1314 (F : FlowMap 𝓡 𝓦) (L ε K₀ CL cw : ℝ) : Prop where
  θ_eq : F.θ = 2 - L ^ ε
  lam_eq : F.lam = L ^ ((3 + ε) / 2)
  cw_pos : 0 < cw
  xi_bd : ∀ u, boxNorm ε cw u ≤ 1 → |F.xi u| ≤ K₀ * ε ^ (11 / 4 - 1 / 64 : ℝ)
  rho_bd : ∀ u, boxNorm ε cw u ≤ 1 → |F.rho u| ≤ CL * ε ^ (2 : ℝ)
  U_bd : ∀ u, boxNorm ε cw u ≤ 1 → ‖F.U u‖ ≤ L ^ (-(1 / 4) : ℝ) * ε ^ (11 / 4 - 1 / 64 : ℝ)
  w_bd : ∀ w, ‖w‖ ≤ cw → ‖F.v0 + F.lin w‖ ≤ cw * (1 / 4)
  lin_bd : ∀ w, ‖F.lin w‖ ≤ L ^ (-(1 / 4) : ℝ) * ‖w‖
  xi_lip : ∀ u u', boxNorm ε cw u ≤ 1 / 4 → boxNorm ε cw u' ≤ 1 / 4 →
    |F.xi u - F.xi u'| ≤ K₀ * ε ^ (11 / 4 - 1 / 64 : ℝ) * boxNorm ε cw (u - u')
  rho_lip : ∀ u u', boxNorm ε cw u ≤ 1 / 4 → boxNorm ε cw u' ≤ 1 / 4 →
    |F.rho u - F.rho u'| ≤ K₀ * L ^ (3 / 2 : ℝ) * ε ^ (5 / 2 : ℝ) * boxNorm ε cw (u - u')
  U_lip : ∀ u u', boxNorm ε cw u ≤ 1 / 4 → boxNorm ε cw u' ≤ 1 / 4 →
    ‖F.U u - F.U u'‖ ≤ 4 * L ^ (-(1 / 4) : ℝ) * ε ^ (11 / 4 - 1 / 64 : ℝ) * boxNorm ε cw (u - u')

/-- `ε` 充分小的确切含义。 -/
structure Small (L ε K₀ CL : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 1 / 2
  s1 : K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) ≤ 1
  s2 : CL * ε ^ (1 / 64 : ℝ) ≤ 1
  s3 : K₀ * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ) ≤ 1
  s4 : L ^ ε ≤ 2

theorem exists_small (L K₀ CL : ℝ) (hL : 1 ≤ L) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Small L ε K₀ CL := by
  have hp : ∀ (C p : ℝ), 0 < p → ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε ^ p ≤ 1 := by
    intro C p hp
    have h1 : Tendsto (fun ε : ℝ => C * ε ^ p) (𝓝[>] 0) (𝓝 (C * 0 ^ p)) :=
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C
    rw [Real.zero_rpow hp.ne', mul_zero] at h1
    exact h1.eventually_le_const one_pos
  have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L ^ ε ≤ 2 := by
    have h1 : Tendsto (fun ε : ℝ => L ^ ε) (𝓝[>] 0) (𝓝 (L ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by positivity : L ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.rpow_zero] at h1
    exact h1.eventually_le_const one_lt_two
  have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 2 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have h := (hp K₀ (1 / 4 - 1 / 64) (by norm_num)).and ((hp CL (1 / 64) (by norm_num)).and
    ((hp (K₀ * L ^ (3 / 2 : ℝ)) (1 / 2 + 1 / 64) (by norm_num)).and (h4.and h5)))
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨ε₁, hε₁, fun ε h0 h1 => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hsub ⟨h0, h1⟩
    exact ⟨h0, a5, a1, a2, a3, a4⟩⟩

theorem B1314.bounds {F : FlowMap 𝓡 𝓦} {L ε K₀ CL cw : ℝ} (h : B1314 F L ε K₀ CL cw)
    (hL : (65536 : ℝ) ≤ L) (hs : Small L ε K₀ CL) :
    Bounds F (ε ^ (3 / 2 : ℝ)) (ε ^ (2 - 1 / 64 : ℝ)) (ε ^ (11 / 4 - 1 / 64 : ℝ)) cw
      (K₀ * ε ^ (5 / 4 - 1 / 64 : ℝ)) (CL * ε ^ (1 / 64 : ℝ)) (K₀ * ε ^ (5 / 4 - 1 / 64 : ℝ))
      (K₀ * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ)) (1 - ε) (1 + ε) := by
  have hε := hs.pos
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : 8 ≤ Real.log L := by
    have h1 : Real.log (65536 : ℝ) ≤ Real.log L := Real.log_le_log (by norm_num) hL
    have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h3
    linarith
  -- `L^{-1/4} ≤ 1/16`
  have hLq : L ^ (-(1 / 4) : ℝ) ≤ 1 / 16 := by
    have h1 : L ^ (-(1 / 4) : ℝ) ≤ (65536 : ℝ) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hL (by norm_num)
    have h2 : (65536 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / 16 := by
      rw [show (65536 : ℝ) = 16 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    linarith
  have hLε : 1 + 8 * ε ≤ L ^ ε := by
    rw [Real.rpow_def_of_pos hL0]
    have := Real.add_one_le_exp (Real.log L * ε)
    nlinarith
  have hlam : L ≤ L ^ ((3 + ε) / 2) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hx : K₀ * ε ^ (5 / 4 - 1 / 64 : ℝ) ≤ ε := by
    have h1 : ε ^ (5 / 4 - 1 / 64 : ℝ) = ε ^ (1 / 4 - 1 / 64 : ℝ) * ε := by
      rw [← Real.rpow_add_one hε.ne']; norm_num
    rw [h1, ← mul_assoc]
    nlinarith [hs.s1]
  have hle : ∀ {t : ℝ}, t ≤ 1 / 4 → t ≤ 1 := fun ht => by linarith
  have ea : ε ^ (3 / 2 : ℝ) * (K₀ * ε ^ (5 / 4 - 1 / 64 : ℝ)) =
      K₀ * ε ^ (11 / 4 - 1 / 64 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hε]; norm_num
  have eb : ε ^ (2 - 1 / 64 : ℝ) * (CL * ε ^ (1 / 64 : ℝ)) = CL * ε ^ (2 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hε]; norm_num
  have eb' : ε ^ (2 - 1 / 64 : ℝ) * (K₀ * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ)) =
      K₀ * L ^ (3 / 2 : ℝ) * ε ^ (5 / 2 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hε]; norm_num
  have hd : 0 < ε ^ (11 / 4 - 1 / 64 : ℝ) := Real.rpow_pos_of_pos hε _
  exact
    { a_pos := Real.rpow_pos_of_pos hε _
      b_pos := Real.rpow_pos_of_pos hε _
      d_pos := hd
      c_pos := h.cw_pos
      θ_nonneg := by rw [h.θ_eq]; linarith [hs.s4]
      lam_pos := by rw [h.lam_eq]; positivity
      κ_nonneg := by linarith [hs.half]
      κ_le := by linarith
      ρ_gt := by linarith
      xi_bd := fun u hu => by rw [ea]; exact h.xi_bd u (hle hu)
      rho_bd := fun u hu => by rw [eb]; exact h.rho_bd u (hle hu)
      U_bd := fun u hu => (h.U_bd u (hle hu)).trans (by nlinarith)
      w_bd := h.w_bd
      xi_lip := fun u u' hu hu' => by rw [ea]; exact h.xi_lip u u' hu hu'
      rho_lip := fun u u' hu hu' => by rw [eb']; exact h.rho_lip u u' hu hu'
      U_lip := fun u u' hu hu' => (h.U_lip u u' hu hu').trans (by
        have h1 : 0 ≤ boxNorm ε cw (u - u') := by
          unfold boxNorm nrm; exact (abs_nonneg _).trans (le_max_left _ _)
        refine mul_le_mul_of_nonneg_right ?_ h1
        nlinarith [hs.half])
      lin_bd := fun w => (h.lin_bd w).trans
        (mul_le_mul_of_nonneg_right (by linarith [hs.half]) (norm_nonneg _))
      num1 := by rw [h.θ_eq]; linarith
      num2 := by rw [h.θ_eq]; linarith
      num3 := by rw [h.lam_eq]; linarith [hs.s2]
      num4 := by rw [h.lam_eq]; linarith [hs.s3, hs.half] }

/-- **引理 8.1**。 -/
theorem lemma_8_1 (L K₀ CL : ℝ) (hL : (65536 : ℝ) ≤ L) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (F : FlowMap 𝓡 𝓦) (cw : ℝ), B1314 F L ε K₀ CL cw →
      (∀ g₀ : ℝ, |g₀| ≤ 1 / 32 * ε ^ (3 / 2 : ℝ) →
        ∃! μ₀ : ℝ, |μ₀| ≤ 1 / 4 * ε ^ (2 - 1 / 64 : ℝ) ∧
          ∀ k, boxNorm ε cw (F.f^[k] (g₀, μ₀, 0, 0)) ≤ 1 / 4) ∧
      ∀ u u' : State 𝓡 𝓦, (∀ k, boxNorm ε cw (F.f^[k] u) ≤ 1 / 4) →
        (∀ k, boxNorm ε cw (F.f^[k] u') ≤ 1 / 4) →
        ∀ k, boxNorm ε cw (F.f^[k] u - F.f^[k] u') ≤ (1 - ε) ^ k * boxNorm ε cw (u - u') := by
  obtain ⟨ε₀, h0, hsm⟩ := exists_small L K₀ CL (by linarith)
  refine ⟨ε₀, h0, fun ε hε hε' F cw hF => ?_⟩
  have hB := hF.bounds hL (hsm ε hε hε')
  refine ⟨fun g₀ hg => ?_, fun u u' hu hu' k => orbit_contraction hB hu hu' k⟩
  have ha := hB.a_pos
  have h1 := existsUnique_critical hB (g₀ := g₀) (R₀ := (0 : 𝓡)) (w₀ := (0 : 𝓦)) (by linarith)
    (by rw [norm_zero]; linarith [hB.d_pos]) (by rw [norm_zero]; linarith [hB.c_pos])
  simpa only [div_eq_inv_mul, one_div, boxNorm, mul_one] using h1

end BMS

end ConformalPhi4
