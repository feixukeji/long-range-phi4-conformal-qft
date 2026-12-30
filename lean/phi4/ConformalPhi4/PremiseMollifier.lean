import ConformalPhi4.Statement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith

/-! 定理 F 的紫外磨光函数在单位尺度上的构造。 -/

open MeasureTheory
open scoped ContDiff

namespace ConformalPhi4.Mollifier

private theorem integral_scale3 (f : R3 → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ x, ℓ ^ (3 : ℕ) * f (ℓ • x)) = ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_smul volume f ℓ,
    show Module.finrank ℝ R3 = 3 by simp, abs_of_pos (by positivity), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_pos hℓ _).ne', one_mul]

/-- 积分保持不变的紫外磨光函数缩放。 -/
noncomputable def scaled (ρ : Mollifier R3) {ℓ : ℝ} (hℓ : 0 < ℓ) : Mollifier R3 where
  toFun x := ℓ ^ (3 : ℕ) * ρ.toFun (ℓ • x)
  smooth := contDiff_const.mul (ρ.smooth.comp (contDiff_id.const_smul ℓ))
  compact := (ρ.compact.comp_homeomorph (Homeomorph.smulOfNeZero ℓ hℓ.ne')).mul_left
  invariant A x := by rw [← A.map_smul, ρ.invariant]
  integral_eq_one := (integral_scale3 ρ.toFun hℓ).trans ρ.integral_eq_one

@[simp]
theorem scaled_apply (ρ : Mollifier R3) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : R3) :
    (ρ.scaled hℓ).toFun x = ℓ ^ (3 : ℕ) * ρ.toFun (ℓ • x) := rfl

/-- 选定的单位尺度不改变 `SD.LK` 所用的磨光函数 L¹ 质量。 -/
theorem scaled_abs_integral (ρ : Mollifier R3) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ x, |(ρ.scaled hℓ).toFun x|) = ∫ x, |ρ.toFun x| := by
  simp only [scaled_apply, abs_mul, abs_of_pos (pow_pos hℓ 3)]
  exact integral_scale3 (fun x => |ρ.toFun x|) hℓ

/-- 欧氏支集半径可缩到 1/16，尺度只依赖给定的磨光函数。 -/
theorem exists_small_support (ρ : Mollifier R3) :
    ∃ (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ ∧
      ∀ x : R3, (1 / 16 : ℝ) < ‖x‖ → (ρ.scaled hℓ).toFun x = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : R3)).mp ρ.compact.isBounded
  let ℓ : ℝ := max 1 (16 * r)
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ1
  refine ⟨ℓ, hℓ, hℓ1, fun x hx => ?_⟩
  rw [scaled_apply]
  suffices hz : ρ.toFun (ℓ • x) = 0 by rw [hz, mul_zero]
  by_contra hne
  have hball := hr (subset_tsupport ρ.toFun hne)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hℓ.le] at hball
  have hlarge : 16 * r ≤ ℓ := le_max_right _ _
  have := mul_lt_mul_of_pos_left hx hℓ
  linarith

end ConformalPhi4.Mollifier

namespace ConformalPhi4.Flow.FC

/-- 可取与外部磨光函数无关的非负光滑径向白噪声核原型。 -/
theorem exists_radial_noise_bump :
    ∃ G : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G ∧
      (∀ x : R3, (1 / 4 : ℝ) ≤ ‖x‖ → G x = 0) ∧
      (∀ x y : R3, ‖x‖ = ‖y‖ → G x = G y) ∧ (∀ x, 0 ≤ G x) ∧ 0 < ∫ x, G x := by
  let G : R3 → ℝ := fun x => Real.smoothTransition (1 - 16 * ‖x‖ ^ (2 : ℕ))
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hs : ∀ x : R3, (1 / 4 : ℝ) ≤ ‖x‖ → G x = 0 := by
    intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg (‖x‖ - 1 / 4)])
  have hc : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (1 / 4)) fun x hx => hs x ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hr : ∀ x y : R3, ‖x‖ = ‖y‖ → G x = G y := fun x y hxy => by dsimp [G]; rw [hxy]
  have hn : ∀ x, 0 ≤ G x := fun _ => Real.smoothTransition.nonneg _
  have hzero : G 0 = 1 := by
    apply Real.smoothTransition.one_of_one_le
    simp
  refine ⟨G, hG, hc, hs, hr, hn, ?_⟩
  exact integral_pos_of_integrable_nonneg_nonzero hG.continuous
    (hG.continuous.integrable_of_hasCompactSupport hc) hn (by rw [hzero]; exact one_ne_zero)

end ConformalPhi4.Flow.FC
