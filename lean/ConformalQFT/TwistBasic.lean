import ConformalQFT.Circle
import ConformalQFT.Schur

/-! The spatial twist and uniform convergence of the covariance series. -/

namespace ConformalQFT.Twist

open ConformalPhi4 MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder

noncomputable section

abbrev Index := ℤ × ℤ

def p (T : ℝ) (m : Index) : ℝ := 2 * Real.pi * ((m.1 : ℝ) + 1/2) / T

def q (T : ℝ) (m : Index) : ℝ := Circle.freq T m.2

def b (T : ℝ) (m : Index) := (p T m)^2 + (q T m)^2

def angle (T : ℝ) (m : Index) (x : R3) := p T m * x 1 + q T m * x 2

def cov (s T : ℝ) (w : Index → ℝ) (x : R3) :=
  T⁻¹^2 * ∑' m, w m * Real.cos (angle T m x) * Circle.kernel s T (b T m) (x 0)

/-- The half-integer shift gives a uniform spectral gap, attained at `(0,0)`
and `(-1,0)`. -/
lemma b_lower (T : ℝ) (m : Index) : (Real.pi / T)^2 ≤ b T m := by
  have hh : (1/2 : ℝ)^2 ≤ ((m.1 : ℝ) + 1/2)^2 := by
    rcases le_or_gt 0 m.1 with h | h
    · have hn : 0 ≤ (m.1 : ℝ) := by exact_mod_cast h
      nlinarith
    · have hn : (m.1 : ℝ) ≤ -1 := by exact_mod_cast (show m.1 ≤ -1 by omega)
      nlinarith
  calc
    _ = (2 * Real.pi / T)^2 * (1/2 : ℝ)^2 := by ring
    _ ≤ (2 * Real.pi / T)^2 * ((m.1 : ℝ) + 1/2)^2 :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = (p T m)^2 := by unfold p; ring
    _ ≤ b T m := le_add_of_nonneg_right (sq_nonneg _)

lemma b_pos {T : ℝ} (hT : 0 < T) (m : Index) : 0 < b T m :=
  lt_of_lt_of_le (by positivity) (b_lower T m)

private lemma term_norm_le {s T d : ℝ} (hd : 0 < d) (k : ℤ) (t : ℝ) :
    ‖((Circle.freq T k)^2 + d)^(-s) * Real.cos (Circle.freq T k * t)‖ ≤
      ((Circle.freq T k)^2 + d)^(-s) := by
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma summable_time {s T d : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (hd : 0 < d) (t : ℝ) :
    Summable (fun k : ℤ => ((Circle.freq T k)^2 + d)^(-s) * Real.cos (Circle.freq T k * t)) :=
  (Circle.summable hs hT hd).of_norm_bounded fun k => term_norm_le hd k t

private lemma continuous_kernel {s T d : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (hd : 0 < d) : Continuous (Circle.kernel s T d) := by
  unfold Circle.kernel
  exact continuous_const.mul (continuous_tsum (fun _ => by fun_prop)
    (Circle.summable hs hT hd) (term_norm_le hd))

private def bound (s T : ℝ) :=
  T⁻¹ * ∑' k : ℤ, ((Circle.freq T k)^2 + (Real.pi / T)^2)^(-s)

private lemma kernel_bound {s T : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (m : Index) (t : ℝ) : ‖Circle.kernel s T (b T m) t‖ ≤ bound s T := by
  have hd : 0 < (Real.pi / T)^2 := by positivity
  rw [Circle.kernel, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hT).le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hT).le
  refine tsum_of_norm_bounded (Circle.summable hs hT hd).hasSum fun k => ?_
  refine (term_norm_le (b_pos hT m) k t).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right (b_lower T m) _)
    (by linarith [hs.1])

private lemma mode_bound {s T : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (w : Index → ℝ) (m : Index) (x : R3) :
    ‖w m * Real.cos (angle T m x) * Circle.kernel s T (b T m) (x 0)‖ ≤
      ‖w m‖ * bound s T := by
  rw [norm_mul, norm_mul]
  refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) ?_)
    (kernel_bound hs hT m _) (norm_nonneg _) (norm_nonneg _)
  exact Real.abs_cos_le_one _

lemma summable_spatial {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1)
    (hT : 0 < T) (hsum : Summable w) (x : R3) :
    Summable (fun m => w m * Real.cos (angle T m x) * Circle.kernel s T (b T m) (x 0)) :=
  (hsum.norm.mul_right (bound s T)).of_norm_bounded fun m => mode_bound hs hT w m x

theorem continuous_cov {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1)
    (hT : 0 < T) (hsum : Summable w) : Continuous (cov s T w) := by
  unfold cov
  refine continuous_const.mul (continuous_tsum ?_ (hsum.norm.mul_right (bound s T))
    (mode_bound hs hT w))
  intro m
  have hc (i : Fin 3) : Continuous (fun x : R3 => x i) := PiLp.continuous_apply 2 _ i
  refine Continuous.mul ?_ ((continuous_kernel hs hT (b_pos hT m)).comp (hc 0))
  unfold angle
  exact continuous_const.mul (Real.continuous_cos.comp
    ((continuous_const.mul (hc 1)).add (continuous_const.mul (hc 2))))

end
end ConformalQFT.Twist
