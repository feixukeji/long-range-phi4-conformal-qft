import ConformalQFT.Twist
import ConformalQFT.IncrementSymmetry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A uniform bound on covariance increments for the twisted Gaussian process. -/

namespace ConformalQFT.Twist

open ConformalPhi4

private lemma cos_gap {r u : ℝ} (hu : |u| ≤ r) :
    1 - Real.cos u ≤ 2 * r^(1/4:ℝ) := by
  rcases le_total r 1 with hr | hr
  · have h : |1 - Real.cos u| ≤ |u| := by
      simpa only [Real.cos_zero, zero_sub, abs_neg] using Real.abs_cos_sub_cos_le 0 u
    have hr' := (abs_nonneg u).trans hu
    have hp := Real.self_le_rpow_of_le_one hr' hr (show (1/4:ℝ) ≤ 1 by norm_num)
    linarith [le_abs_self (1 - Real.cos u)]
  · linarith [Real.neg_one_le_cos u, Real.one_le_rpow hr (show 0 ≤ (1/4:ℝ) by norm_num)]

private lemma cos_product_gap {r u v : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) :
    1 - Real.cos u * Real.cos v ≤ 4 * r^(1/4:ℝ) := by
  have h := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (sub_nonneg.mpr (Real.cos_le_one v))
  linarith [cos_gap hu, cos_gap hv]

/-- The square root of the full eigenvalue bounds each of the three frequencies. -/
private lemma phase_bound (T : ℝ) (m : Index) (k : ℤ) (x : R3) :
    1 - Real.cos (angle T m x) * Real.cos (Circle.freq T k * x 0) ≤
      4 * (2 * Real.sqrt ((Circle.freq T k)^2 + b T m) * ‖x‖)^(1/4:ℝ) := by
  let L := (Circle.freq T k)^2 + b T m
  have ha (a : ℝ) (i : Fin 3) (h : a^2 ≤ L) :
      |a * x i| ≤ Real.sqrt L * ‖x‖ := by
    rw [abs_mul, ← Real.sqrt_sq_eq_abs a]
    exact mul_le_mul (Real.sqrt_le_sqrt h) (PiLp.norm_apply_le x i)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have hp : (p T m)^2 ≤ L := by unfold L b; nlinarith [sq_nonneg (Circle.freq T k), sq_nonneg (q T m)]
  have hq : (q T m)^2 ≤ L := by unfold L b; nlinarith [sq_nonneg (Circle.freq T k), sq_nonneg (p T m)]
  have hf : (Circle.freq T k)^2 ≤ L :=
    le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply cos_product_gap
  · refine (abs_add_le _ _).trans ?_
    rw [mul_assoc, two_mul]
    exact add_le_add (ha _ 1 hp) (ha _ 2 hq)
  · refine (ha _ 0 hf).trans ?_
    rw [mul_assoc, two_mul]
    exact le_add_of_nonneg_right (by positivity)

/-- Absorb the quarter power of the frequency into the spectral multiplier.
The remaining bound is uniform in the spatial index, including at `k = 0`. -/
private lemma term_increment {s T : ℝ} (hs : s ∈ Set.Ioo (3/4:ℝ) 1) (hT : 0 < T)
    (m : Index) (k : ℤ) (x : R3) :
    ((Circle.freq T k)^2 + b T m)^(-s) *
        (1 - Real.cos (angle T m x) * Real.cos (Circle.freq T k * x 0)) ≤
      ((Circle.freq T k)^2 + (Real.pi / T)^2)^(-(s - 1/8)) *
        (4 * (2:ℝ)^(1/4:ℝ) * ‖x‖^(1/4:ℝ)) := by
  let L := (Circle.freq T k)^2 + b T m
  have hL : 0 < L := add_pos_of_nonneg_of_pos (sq_nonneg _) (b_pos hT m)
  calc
    _ ≤ L^(-s) * (4 * (2 * Real.sqrt L * ‖x‖)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (phase_bound T m k x) (Real.rpow_nonneg hL.le _)
    _ = L^(-(s - 1/8)) * (4 * (2:ℝ)^(1/4:ℝ) * ‖x‖^(1/4:ℝ)) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg x),
        Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le,
        show -(s - 1/8) = -s + (1/2) * (1/4) by ring, Real.rpow_add hL]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right (b_lower T m) _)
        (by linarith [hs.1])

private noncomputable def timeBound (s T : ℝ) : ℝ :=
  T⁻¹ * (∑' k : ℤ, ((Circle.freq T k)^2 + (Real.pi / T)^2)^(-(s - 1/8))) *
    (4 * (2:ℝ)^(1/4:ℝ))

private lemma mode_increment {s T : ℝ} (hs : s ∈ Set.Ioo (3/4:ℝ) 1) (hT : 0 < T)
    (m : Index) (x : R3) :
    Circle.kernel s T (b T m) 0 - Real.cos (angle T m x) * Circle.kernel s T (b T m) (x 0) ≤
      timeBound s T * ‖x‖^(1/4:ℝ) := by
  have hs' : s ∈ Set.Ioo (1/2:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h0 := summable_time hs' hT (b_pos hT m) 0
  have hx := (summable_time hs' hT (b_pos hT m) (x 0)).mul_left (Real.cos (angle T m x))
  have hsum := Circle.summable_of_half_lt (show 1/2 < s - 1/8 by linarith [hs.1]) hT
    (show 0 < (Real.pi / T)^2 by positivity)
  unfold Circle.kernel timeBound
  rw [mul_left_comm (Real.cos _) T⁻¹, ← mul_sub, mul_assoc (T⁻¹ * _), mul_assoc T⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hT).le
  rw [← tsum_mul_left, ← h0.tsum_sub hx, ← tsum_mul_right]
  refine (h0.sub hx).tsum_le_tsum (fun k => ?_) (hsum.mul_right _)
  rw [mul_zero, Real.cos_zero, mul_left_comm (Real.cos (angle T m x)), ← mul_sub]
  exact term_increment hs hT m k x

/-- For this weaker exponent the uniform mode estimate needs only summable
spatial weights. -/
theorem increment_of_summable {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (3/4:ℝ) 1)
    (hT : 0 < T) (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : R3, cov s T w 0 - cov s T w x ≤ C * ‖x‖^(1/4:ℝ) := by
  let D := T⁻¹^2 * ((∑' m, w m) * timeBound s T)
  refine ⟨|D| + 1, by positivity, fun x => ?_⟩
  have hD : D ≤ |D| + 1 := (le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (by positivity))
  have hs' : s ∈ Set.Ioo (1/2:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h0 := summable_spatial hs' hT hsum 0
  have hx := summable_spatial hs' hT hsum x
  unfold cov D
  rw [← mul_sub, mul_assoc (T⁻¹^2), mul_assoc (∑' m, w m)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← h0.tsum_sub hx, ← tsum_mul_right]
  refine (h0.sub hx).tsum_le_tsum (fun m => ?_) (hsum.mul_right _)
  have hz : angle T m 0 = 0 := by simp [angle]
  rw [hz, Real.cos_zero, mul_one, PiLp.zero_apply, mul_assoc (w m), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (mode_increment hs hT m x) (hw m)

theorem increment {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (3/4:ℝ) 1) (hT : 0 < T)
    (hw : ∀ m, 0 ≤ w m) (hsum : Summable (fun m => w m * (1 + b T m))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : R3, cov s T w 0 - cov s T w x ≤ C * ‖x‖^(1/4:ℝ) := by
  refine increment_of_summable hs hT hw (Summable.of_nonneg_of_le hw (fun m => ?_) hsum)
  exact le_mul_of_one_le_right (hw m) (le_add_of_nonneg_right (b_pos hT m).le)

end ConformalQFT.Twist
