import ConformalQFT.ShellMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Uniform error for the rescaled Stieltjes weight of the lattice shells. -/

namespace ConformalQFT.Lattice.Shell
open Set

/-- Bound the mass ratio by an exponential with the correct constant term.
This uses the series comparison `cosh t ≤ exp (t²/2)`. -/
private lemma ratio_bounds {x : ℝ} (hx : 0 < x) :
    1 ≤ mass x / x^2 ∧ mass x / x^2 ≤ Real.exp (x^2/32) := by
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hx), one_mul]
    have h : 0 ≤ x/8 := by positivity
    have hs := pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
    rw [mass, show x/4 = 2*(x/8) by ring, Real.cosh_two_mul, Real.cosh_sq]
    linarith
  · let u := x^2/32
    have he := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg u) (Real.exp_pos u).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at he
    have hc : Real.cosh (x/4) ≤ Real.exp u := by
      rw [show u = (x/4)^2/2 by unfold u; ring]
      exact Real.cosh_le_exp_half_sq _
    rw [div_le_iff₀ (sq_pos_of_pos hx), mass]
    unfold u at he hc
    linarith

theorem mass_ratio_error : ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ x > (0:ℝ),
    (mass x / x^2)^(-s) ∈ Ioc (0:ℝ) 1 ∧ |(mass x / x^2)^(-s) - 1| ≤ C * x^2 := by
  refine ⟨1/32, by norm_num, fun s hs x hx => ?_⟩
  obtain ⟨hl,hu⟩ := ratio_bounds hx
  have hp := zero_lt_one.trans_le hl
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith [hs.1] : -s ≤ 0)
  refine ⟨⟨Real.rpow_pos_of_pos hp _,h1⟩, ?_⟩
  have h0 : 1 - x^2/32 ≤ (mass x / x^2)^(-s) := by
    calc
      _ ≤ Real.exp (-(x^2/32)) := Real.one_sub_le_exp_neg _
      _ = (Real.exp (x^2/32))⁻¹ := Real.exp_neg _
      _ ≤ (mass x / x^2)⁻¹ := inv_anti₀ hp hu
      _ = (mass x / x^2)^(-1:ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith [hs.2])
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

end ConformalQFT.Lattice.Shell
