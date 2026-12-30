import ConformalQFT.MeshModeLocal
import ConformalPhi4.Determined

/-! Uniform derivative estimates for the cardinal interpolant of a plane
wave. Taylor expansion takes place in physical coordinates at the point
where the derivative is evaluated. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace Mode
noncomputable section

lemma smooth_plane (p : ℝ) : ContDiff ℝ ∞ (plane p) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

lemma plane_deriv (p x : ℝ) (n : ℕ) :
    iteratedDeriv n (plane p) x = plane p x * ((p:ℂ) * Complex.I)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (plane p) = fun y => plane p y * ((p:ℂ) * Complex.I) := by
      funext y
      unfold plane
      simpa only [mul_one] using
        (((hasDerivAt_id' y).const_mul p).ofReal_comp.mul_const Complex.I).cexp.deriv
    rw [he, iteratedDeriv_mul_const_field, ih, pow_succ, mul_assoc]

/-- The first `m` Taylor terms at `x`, including the empty sum for `m = 0`. -/
private def approx (p x y : ℝ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range m, (↑((y-x)^j) : ℂ) * (iteratedDeriv j (plane p) x / j.factorial)

private lemma approx_error (p x y : ℝ) (m : ℕ) :
    ‖plane p y - approx p x y m‖ ≤ (|p| * |y-x|)^m := by
  have he : plane p y = plane p x * plane p (y-x) := by
    unfold plane
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha : approx p x y m = plane p x *
      ∑ j ∈ Finset.range m, (↑(p*(y-x)) * Complex.I)^j / j.factorial := by
    rw [approx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [plane_deriv, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, mul_pow, mul_pow]
    ring
  rw [ha, he, ← mul_sub, norm_mul,
    show ‖plane p x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, ← abs_mul]
  exact (ConformalPhi4.Determined.exp_rem m (p*(y-x))).trans
    (div_le_self (by positivity) (by exact_mod_cast m.factorial_pos))

variable {K : 𝓢(ℝ,ℝ)} {d : ℝ}

private lemma approx_sum (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hd : 0 < d) (p x : ℝ) (n m : ℕ) (hm : m ≤ 11) :
    ∑ z ∈ stencil (x/d), (weight K d x n z : ℂ) * approx p x (d*z) m =
      if n < m then iteratedDeriv n (plane p) x else 0 := by
  simp only [approx, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range m, if n = j then iteratedDeriv j (plane p) x else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ 20 := by have := Finset.mem_range.mp hj; omega
      simp only [← mul_assoc, ← Complex.ofReal_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
        weight_moment hs hr hd x n hj']
      split
      · rw [Complex.ofReal_natCast, mul_div_cancel₀ _ (by exact_mod_cast j.factorial_ne_zero)]
      · rw [Complex.ofReal_zero, zero_mul]
    _ = _ := by simp only [Finset.sum_ite_eq, Finset.mem_range]

/-- With `m = n` the Taylor contribution vanishes. With `m = n+1` it is
exactly the derivative of the plane wave. -/
lemma remainder_bound (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hd : 0 < d) (p x : ℝ) (n m : ℕ) (hm : m ≤ 11)
    {M : ℝ} (hM : SchwartzMap.seminorm ℝ 0 n K ≤ M) :
    ‖iteratedDeriv n (mode K d p) x -
      (if n < m then iteratedDeriv n (plane p) x else 0)‖ ≤
      27 * M * 14^11 * (d⁻¹^n * d^m) * |p|^m := by
  have hM' : 0 ≤ M := (apply_nonneg _ _).trans hM
  rw [mode_deriv hs, ← approx_sum hs hr hd p x n m hm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _z ∈ stencil (x/d), d⁻¹^n * M * (|p| * (14*d))^m := by
      refine norm_sum_le_of_le _ fun z hz => ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((weight_bound K hd x n z).trans
        (mul_le_mul_of_nonneg_left hM (by positivity)))
        ((approx_error p x (d*z) m).trans (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (stencil_dist hd hz) (abs_nonneg _)) _))
        (norm_nonneg _) (by positivity)
    _ = 27 * M * 14^m * (d⁻¹^n * d^m) * |p|^m := by
      rw [Finset.sum_const, stencil_card, nsmul_eq_mul, mul_pow, mul_pow]
      push_cast
      ring
    _ ≤ _ := by gcongr; norm_num

end
end Mode

open Mode

/-- Uniform plane wave and interpolation error bounds, including zero
frequency and derivative order zero. -/
theorem mode_bounds {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n)) :
    ∃ C > (0:ℝ), ∀ d > (0:ℝ), ∀ p : ℝ, ContDiff ℝ ∞ (mode K d p) ∧
      ∀ n : ℕ, n ≤ 10 → ∀ x : ℝ,
        ‖iteratedDeriv n (mode K d p) x‖ ≤ C * |p|^n ∧
        ‖iteratedDeriv n (mode K d p - plane p) x‖ ≤ C * d * |p|^(n+1) := by
  let M := (∑ n ∈ Finset.range 11, SchwartzMap.seminorm ℝ 0 n K) + 1
  have hpos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) zero_lt_one
  refine ⟨27 * M * 14^11, by positivity, fun d hd p => ⟨smooth_mode hs d p, ?_⟩⟩
  intro n hn x
  have hM : SchwartzMap.seminorm ℝ 0 n K ≤ M :=
    (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 j K)
      (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (show n < 11 by omega))).trans
      (le_add_of_nonneg_right zero_le_one)
  have hcancel : d⁻¹^n * d^n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
  constructor
  · simpa only [lt_self_iff_false, if_false, sub_zero, hcancel, mul_one] using
      remainder_bound hs hr hd p x n n (by omega) hM
  · rw [iteratedDeriv_sub (contDiff_infty.mp (smooth_mode hs d p) n).contDiffAt
      (contDiff_infty.mp (smooth_plane p) n).contDiffAt]
    have h := remainder_bound hs hr hd p x n (n+1) (by omega) hM
    rw [if_pos (Nat.lt_succ_self n), pow_succ d, ← mul_assoc (d⁻¹^n), hcancel, one_mul] at h
    exact h

end ConformalQFT.Lattice.Mesh
