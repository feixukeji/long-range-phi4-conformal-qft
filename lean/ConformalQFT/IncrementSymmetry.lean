import ConformalQFT.Twist

/-! Symmetries of the twisted covariance. Each identity holds term by term,
so these statements require no restrictions on the weights. -/

namespace ConformalQFT.Twist

open ConformalPhi4

theorem even_cov (s T : ℝ) (w : Index → ℝ) (x y : R3) :
    cov s T w (x-y) = cov s T w (y-x) := by
  have h (m : Index) : angle T m (x-y) = -angle T m (y-x) := by
    simp only [angle, PiLp.sub_apply]
    ring
  have ht : (x-y) 0 = -(y-x) 0 := by simp only [PiLp.sub_apply, neg_sub]
  simp only [cov, h, ht, Circle.kernel, mul_neg, Real.cos_neg]

theorem reflect_cov (s T : ℝ) (w : Index → ℝ) (x y : R3) :
    cov s T w (Plane.time.θ x - Plane.time.θ y) = cov s T w (x-y) := by
  have h (m : Index) : angle T m (Plane.time.θ x - Plane.time.θ y) = angle T m (x-y) := by
    simp [angle, Plane.theta_apply, Plane.time]
  have ht : (Plane.time.θ x - Plane.time.θ y) 0 = -(x-y) 0 := by
    simp [Plane.theta_apply, Plane.time, EuclideanSpace.inner_single_left]
    ring
  simp only [cov, h, ht, Circle.kernel, mul_neg, Real.cos_neg]

private lemma freq_period {T : ℝ} (hT : 0 < T) (k : ℤ) :
    Circle.freq T k * T = (k : ℝ) * (2 * Real.pi) := by
  rw [Circle.freq, div_mul_cancel₀ _ hT.ne', mul_comm]

private lemma kernel_period (s : ℝ) {T : ℝ} (hT : 0 < T) (d t : ℝ) :
    Circle.kernel s T d (t + T) = Circle.kernel s T d t := by
  simp only [Circle.kernel, mul_add, freq_period hT, Real.cos_add_int_mul_two_pi]

private lemma cos_translate {T : ℝ} (hT : 0 < T) (x : R3) (m : Index) (i : Fin 3) :
    Real.cos (angle T m (x + EuclideanSpace.single i T)) =
      (if i = 1 then (-1:ℝ) else 1) * Real.cos (angle T m x) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simp [angle]
  · have hp : p T m * T = (m.1 : ℝ) * (2 * Real.pi) + Real.pi := by
      rw [p, div_mul_cancel₀ _ hT.ne']
      ring
    have he : angle T m (x + EuclideanSpace.single 1 T) =
        angle T m x + (m.1 : ℝ) * (2 * Real.pi) + Real.pi := by
      simp [angle, mul_add, hp]
      ring
    rw [he, Real.cos_add_pi, Real.cos_add_int_mul_two_pi]
    simp
  · have hq : q T m * T = (m.2 : ℝ) * (2 * Real.pi) := freq_period hT _
    have he : angle T m (x + EuclideanSpace.single 2 T) =
        angle T m x + (m.2 : ℝ) * (2 * Real.pi) := by
      simp [angle, mul_add, hq, add_assoc]
    rw [he, Real.cos_add_int_mul_two_pi]
    simp

theorem translate_cov (s : ℝ) {T : ℝ} (hT : 0 < T) (w : Index → ℝ) (x : R3) (i : Fin 3) :
    cov s T w (x + EuclideanSpace.single i T) =
      (if i = 1 then (-1:ℝ) else 1) * cov s T w x := by
  have ht (d : ℝ) : Circle.kernel s T d ((x + EuclideanSpace.single i T) 0) =
      Circle.kernel s T d (x 0) := by
    by_cases hi : i = 0
    · subst i
      simpa using kernel_period s hT d (x 0)
    · simp [Ne.symm hi]
  unfold cov
  rw [mul_left_comm (if i = 1 then (-1:ℝ) else 1) (T⁻¹^2)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [ht, cos_translate hT]
  ring

end ConformalQFT.Twist
