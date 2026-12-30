import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! B14 所用的复直线 Cauchy 估计。 -/

open Metric Set

namespace ConformalPhi4.BMS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- 两个盒半径不超过 1/4 的点之间，仅需沿复直线的解析性。
陪域可为非完备的赋范空间。 -/
theorem cauchy_line_lipschitz {f : V → W} {u v : V} {M : ℝ}
    (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4)
    (hf : DifferentiableOn ℂ (fun z : ℂ => f (u + z • (v - u)))
      {z : ℂ | ‖u + z • (v - u)‖ < 1})
    (hM : ∀ w : V, ‖w‖ ≤ 1 → ‖f w‖ ≤ M) :
    ‖f v - f u‖ ≤ 4 * M * ‖v - u‖ := by
  by_cases huv : v = u
  · simp [huv]
  have hd : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  let r : ℝ := (4 * ‖v - u‖)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let S := segment ℝ (0 : ℂ) 1
  have hw (c : ℂ) (hc : c ∈ S) : ‖u + c • (v - u)‖ ≤ 1 / 4 := by
    obtain ⟨a, b, ha, hb, hab, hc⟩ := hc
    have hc' : (b : ℂ) = c := by simpa [Algebra.smul_def] using hc
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [← hc']
    have heq : u + (b : ℂ) • (v - u) = (a : ℂ) • u + (b : ℂ) • v := by
      nth_rewrite 1 [← one_smul ℂ u]
      rw [← hab', add_smul, smul_sub]
      abel
    rw [heq]
    calc
      _ ≤ a * ‖u‖ + b * ‖v‖ := by
        simpa [norm_smul, Complex.norm_real, abs_of_nonneg ha, abs_of_nonneg hb] using
          norm_add_le ((a : ℂ) • u) ((b : ℂ) • v)
      _ ≤ 1 / 4 := by
        have h₁ := mul_le_mul_of_nonneg_left hu ha
        have h₂ := mul_le_mul_of_nonneg_left hv hb
        linarith
  have hball (c : ℂ) (hc : c ∈ S) :
      closedBall c r ⊆ {z : ℂ | ‖u + z • (v - u)‖ < 1} := by
    intro z hz
    have hdist : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
    have hmul : r * ‖v - u‖ = 1 / 4 := by
      dsimp [r]
      field_simp [hd.ne']
    have hdiff : u + z • (v - u) = (u + c • (v - u)) + (z - c) • (v - u) := by
      rw [sub_smul]
      abel
    change ‖u + z • (v - u)‖ < 1
    rw [hdiff]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul]
    have := mul_le_mul_of_nonneg_right hdist hd.le
    linarith [hw c hc]
  have hderiv (c : ℂ) (hc : c ∈ S) :
      ‖deriv (fun z : ℂ => f (u + z • (v - u))) c‖ ≤ M / r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.diffContOnCl_ball (hball c hc))
      (fun z hz => hM _ ((hball c hc (sphere_subset_closedBall hz)).le))
  have hdiff (c : ℂ) (hc : c ∈ S) :
      DifferentiableAt ℂ (fun z : ℂ => f (u + z • (v - u))) c :=
    (hf.diffContOnCl_ball (hball c hc)).differentiableAt isOpen_ball (mem_ball_self hr)
  have hS : Convex ℝ S := convex_segment (𝕜 := ℝ) (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ S := left_mem_segment ℝ 0 1
  have h1 : (1 : ℂ) ∈ S := right_mem_segment ℝ 0 1
  have h := hS.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) hdiff hderiv h0 h1
  have hvu : u + (v - u) = v := by abel
  simp only [one_smul, hvu, zero_smul, add_zero, sub_zero, norm_one, mul_one] at h
  calc
    ‖f v - f u‖ ≤ M / r := h
    _ = 4 * M * ‖v - u‖ := by
      dsimp [r]
      rw [div_inv_eq_mul]
      ac_rfl

end ConformalPhi4.BMS
