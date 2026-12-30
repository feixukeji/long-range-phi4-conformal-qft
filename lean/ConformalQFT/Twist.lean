import ConformalQFT.TwistBasic

/-! Ordinary and reflected positivity of the twisted three-dimensional covariance. -/

namespace ConformalQFT.Twist

open ConformalPhi4 MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {n : ℕ}

private lemma psd_scale {r : ℝ} {f : Fin n → Fin n → ℝ} (hr : 0 ≤ r)
    (hf : (Matrix.of fun i j => (f i j : ℂ)).PosSemidef) :
    (Matrix.of fun i j => (↑(r * f i j) : ℂ)).PosSemidef := by
  simp only [Complex.ofReal_mul, ← Complex.real_smul]
  exact hf.smul hr

/-- Entrywise summability suffices: each quadratic form is a finite combination
of the entries and thus has the indicated sum. -/
private lemma psd_tsum {κ : Type} (f : κ → Fin n → Fin n → ℝ)
    (hs : ∀ i j, Summable (fun k => f k i j))
    (hp : ∀ k, (Matrix.of fun i j => (f k i j : ℂ)).PosSemidef) :
    (Matrix.of fun i j => (↑(∑' k, f k i j) : ℂ)).PosSemidef := by
  let A (k : κ) := Matrix.of fun i j => (f k i j : ℂ)
  let M := Matrix.of fun i j => (↑(∑' k, f k i j) : ℂ)
  have h (i j : Fin n) : HasSum (fun k => A k i j) (M i j) :=
    Complex.hasSum_ofReal.mpr (hs i j).hasSum
  refine psd_of_re (IsHermitian.ext fun i j => ?_) fun a => ?_
  · exact (h j i).star.unique ((h i j).congr_fun fun k => (hp k).isHermitian.apply i j)
  · have hq : HasSum (fun k => quadratic (A k) a) (quadratic M a) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => (h i j).mul_left _
    change 0 ≤ (quadratic M a).re
    rw [← (Complex.hasSum_re hq).tsum_eq]
    exact tsum_nonneg fun k => (Complex.nonneg_iff.mp (quadratic_nonneg (hp k) a)).1

/-- A cosine of phase differences is the sum of two real outer products. -/
private lemma psd_cos (u : Fin n → ℝ) :
    (Matrix.of fun i j => (Real.cos (u i - u j) : ℂ)).PosSemidef := by
  let c (i : Fin n) := (Real.cos (u i) : ℂ)
  let d (i : Fin n) := (Real.sin (u i) : ℂ)
  have he : (Matrix.of fun i j => (Real.cos (u i - u j) : ℂ)) =
      vecMulVec c (star c) + vecMulVec d (star d) := by
    ext i j
    simp only [of_apply, Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Matrix.add_apply, vecMulVec, Pi.star_apply, Complex.star_def, c, d, Complex.conj_ofReal]
  rw [he]
  exact (posSemidef_vecMulVec_self_star c).add (posSemidef_vecMulVec_self_star d)

private lemma time_ordinary {s T d : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (hd : 0 < d) (u : Fin n → ℝ) :
    (Matrix.of fun i j => (Circle.kernel s T d (u i - u j) : ℂ)).PosSemidef := by
  unfold Circle.kernel
  refine psd_scale (inv_pos.mpr hT).le ?_
  refine psd_tsum (fun k i j => ((Circle.freq T k)^2 + d)^(-s) *
    Real.cos (Circle.freq T k * (u i - u j))) (fun i j => summable_time hs hT hd _) ?_
  intro k
  refine psd_scale (by positivity) ?_
  simpa only [mul_sub] using psd_cos (fun i => Circle.freq T k * u i)

private lemma time_reflected {s T d : ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (hd : 0 < d) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) (T/2)) :
    (Matrix.of fun i j => (Circle.kernel s T d (u i + u j) : ℂ)).PosSemidef := by
  refine psd_of_re (IsHermitian.ext fun i j => ?_) (Circle.positive hs hT hd n u hu)
  simp [add_comm]

private lemma angle_sub (T : ℝ) (m : Index) (x y : R3) :
    angle T m (x - y) = angle T m x - angle T m y := by
  simp only [angle, PiLp.sub_apply]
  ring

private lemma angle_reflected (T : ℝ) (m : Index) (x : R3) :
    angle T m (Plane.time.θ x) = angle T m x := by
  rw [Plane.theta_apply]
  simp [angle, Plane.time]

private lemma reflected_zero (x : R3) : Plane.time.θ x 0 = -x 0 := by
  rw [Plane.theta_apply]
  simp [Plane.time, EuclideanSpace.inner_single_left]
  ring

private lemma kernel_neg (s T d t : ℝ) :
    Circle.kernel s T d (-t) = Circle.kernel s T d t := by
  simp [Circle.kernel]

/-- For each spatial frequency take the Schur product of the spatial and
temporal matrices, then sum with the nonnegative Fourier weights. -/
private lemma cov_psd {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1)
    (hT : 0 < T) (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) (z : Fin n → Fin n → R3)
    (hspace : ∀ m, (Matrix.of fun i j => (Real.cos (angle T m (z i j)) : ℂ)).PosSemidef)
    (htime : ∀ m, (Matrix.of fun i j =>
      (Circle.kernel s T (b T m) (z i j 0) : ℂ)).PosSemidef) :
    (Matrix.of fun i j => (cov s T w (z i j) : ℂ)).PosSemidef := by
  unfold cov
  refine psd_scale (sq_nonneg _) ?_
  refine psd_tsum (fun m i j => w m * Real.cos (angle T m (z i j)) *
    Circle.kernel s T (b T m) (z i j 0)) (fun i j => summable_spatial hs hT hsum _) ?_
  intro m
  simp only [mul_assoc (w m)]
  refine psd_scale (hw m) ?_
  simp only [Complex.ofReal_mul]
  exact (hspace m).hadamard (htime m)

theorem positive {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1)
    (hT : 0 < T) (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) (n : ℕ) (x : Fin n → R3)
    (ht : ∀ i, x i 0 ∈ Set.Icc (0:ℝ) (T/2)) :
    (Matrix.of fun i j => (cov s T w (Plane.time.θ (x i) - x j) : ℂ)).PosSemidef := by
  refine cov_psd hs hT hw hsum (fun i j => Plane.time.θ (x i) - x j) ?_ ?_
  · intro m
    simp only [angle_sub, angle_reflected]
    exact psd_cos (fun i => angle T m (x i))
  · intro m
    simp only [PiLp.sub_apply, reflected_zero]
    simp only [sub_eq_add_neg, ← neg_add, kernel_neg]
    exact time_reflected hs hT (b_pos hT m) (fun i => x i 0) ht

theorem ordinary {s T : ℝ} {w : Index → ℝ} (hs : s ∈ Set.Ioo (1/2:ℝ) 1)
    (hT : 0 < T) (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) (n : ℕ) (x : Fin n → R3) :
    (Matrix.of fun i j => (cov s T w (x i - x j) : ℂ)).PosSemidef := by
  refine cov_psd hs hT hw hsum (fun i j => x i - x j) ?_ ?_
  · intro m
    simp only [angle_sub]
    exact psd_cos (fun i => angle T m (x i))
  · intro m
    simp only [PiLp.sub_apply]
    exact time_ordinary hs hT (b_pos hT m) (fun i => x i 0)

end
end ConformalQFT.Twist
