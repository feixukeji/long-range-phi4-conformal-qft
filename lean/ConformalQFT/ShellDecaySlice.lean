import ConformalQFT.ShellDecayMass
import Mathlib.Analysis.PSeries

/-! Separate the decay in transverse momentum, the period index and the
mass variable. Two powers suffice for summation over the period index. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap
noncomputable section

/-- Summable bound for the translates in the periodization. -/
def periodWeight (ℓ : ℝ) (j : ℤ) := (1 + (ℓ * (j:ℝ))^2)⁻¹

lemma periodWeight_pos (ℓ : ℝ) (j : ℤ) : 0 < periodWeight ℓ j := by
  unfold periodWeight
  positivity

lemma periodWeight_summable {ℓ : ℝ} (hℓ : 0 < ℓ) : Summable (periodWeight ℓ) := by
  have h := Real.summable_one_div_int_pow.mpr (show 1 < (2:ℕ) by norm_num)
  refine (h.mul_left (ℓ^2)⁻¹).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with j hj
  have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  rw [Real.norm_of_nonneg (periodWeight_pos _ _).le, periodWeight, one_div, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one)

lemma periodWeight_sum_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < ∑' j, periodWeight ℓ j :=
  (periodWeight_pos ℓ 0).trans_le ((periodWeight_summable hℓ).le_tsum 0
    (fun j _ => (periodWeight_pos _ j).le))

lemma periodWeight_sum_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (∑' j, periodWeight ℓ j) ≤ ∑' j, periodWeight 1 j := by
  refine (periodWeight_summable (zero_lt_one.trans_le hℓ)).tsum_le_tsum
    (fun j => ?_) (periodWeight_summable one_pos)
  rw [periodWeight, periodWeight, mul_pow, mul_pow]
  exact inv_anti₀ (by positivity) (by gcongr)

/-- Rapid decay of the squared profile, with a strictly positive constant
even for the zero function. -/
lemma profile_sq_decay (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ t ≥ (0:ℝ), (1+t)^m * (F t)^2 ≤ C := by
  let G := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) F F
  let C := 2 ^ m * (Finset.Iic (m, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) G
  refine ⟨|C| + 1, by positivity, fun t ht => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m,0))
    (k := m) (n := 0) le_rfl le_rfl G t
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg ht] at h
  have he : ‖G t‖ = (F t)^2 := by
    change ‖F t * F t‖ = _
    rw [← sq, Real.norm_of_nonneg (sq_nonneg _)]
  rw [he] at h
  exact h.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))

private lemma weights_le {x η ℓ v : ℝ} (hℓ : 0 < ℓ) (hv : 0 ≤ v) (j : ℤ)
    (h : v ≤ 2 * |freq x j|) (m : ℕ) :
    (1+ℓ*v)^m * (1+(ℓ*η)^2) * (1+(ℓ*(j:ℝ))^2) ≤
      2^m * (1+ℓ*radius x η j)^(m+4) := by
  let u := ℓ * radius x η j
  have hu : 0 ≤ u := mul_nonneg hℓ.le (Real.sqrt_nonneg _)
  have h₁ : 1 + ℓ*v ≤ 2*(1+u) := by
    have he := h.trans (mul_le_mul_of_nonneg_left (freq_le_radius x η j) (by norm_num))
    unfold u
    linarith [mul_le_mul_of_nonneg_left he hℓ.le]
  have h₂ (z : ℝ) (hz : |z| ≤ radius x η j) : 1+(ℓ*z)^2 ≤ (1+u)^2 := by
    have he : |ℓ*z| ≤ u := by
      rw [abs_mul, abs_of_pos hℓ]
      exact mul_le_mul_of_nonneg_left hz hℓ.le
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hs
    linarith [sq_nonneg (1+u), show (1+u)^2 = 1 + 2*u + u^2 by ring]
  calc
    _ ≤ (2*(1+u))^m * (1+u)^2 * (1+u)^2 := by
      gcongr
      · exact h₂ η (eta_le_radius x η j)
      · exact h₂ _ ((freq_ge_int x j).trans (freq_le_radius x η j))
    _ = _ := by rw [mul_pow, pow_add]; unfold u; ring

/-- A weight in `v` may be inserted whenever `v` is bounded by twice
the absolute value of the folded frequency. -/
lemma slice_term_decay (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ ℓ > (0:ℝ), ∀ x η : ℝ, ∀ v ≥ (0:ℝ), ∀ j : ℤ,
      v ≤ 2 * |freq x j| →
      (F (ℓ * radius x η j))^2 * (1+ℓ*v)^m ≤
        C * periodWeight ℓ j / (1+(ℓ*η)^2) := by
  obtain ⟨C, hc, hC⟩ := profile_sq_decay F (m+4)
  refine ⟨2^m * C, by positivity, fun ℓ hℓ x η v hv j hj => ?_⟩
  have ht := hC (ℓ * radius x η j) (mul_nonneg hℓ.le (Real.sqrt_nonneg _))
  rw [periodWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    mul_assoc ((F _) ^ 2), mul_assoc ((F _) ^ 2)]
  refine (mul_le_mul_of_nonneg_left (weights_le hℓ hv j hj m) (sq_nonneg _)).trans ?_
  rw [mul_left_comm, mul_comm ((F _) ^ 2)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- The period sum is absolutely convergent, with a summable bound uniform
in the two continuous variables at fixed length. -/
lemma slice_summable (F : 𝓢(ℝ,ℝ)) {ℓ : ℝ} (hℓ : 0 < ℓ) (x η : ℝ) :
    Summable (fun j : ℤ => (F (ℓ * radius x η j))^2) := by
  obtain ⟨C, -, h⟩ := slice_term_decay F 0
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
    (((periodWeight_summable hℓ).mul_left C).div_const (1+(ℓ*η)^2))
  simpa only [pow_zero, mul_one] using h ℓ hℓ x η 0 le_rfl j (by positivity)

lemma slice_decay (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ ℓ > (0:ℝ), ∀ x η : ℝ, ∀ v ≥ (0:ℝ),
      (∀ j, v ≤ 2 * |freq x j|) →
      slice F ℓ x η * (1+ℓ*v)^m ≤
        C * (∑' j, periodWeight ℓ j) / (1+(ℓ*η)^2) := by
  obtain ⟨C, hc, h⟩ := slice_term_decay F m
  refine ⟨C, hc, fun ℓ hℓ x η v hv he => ?_⟩
  rw [slice, ← tsum_mul_right, ← tsum_mul_left, ← tsum_div_const]
  exact ((slice_summable F hℓ x η).mul_right _).tsum_le_tsum
    (fun j => h ℓ hℓ x η v hv j (he j))
    (((periodWeight_summable hℓ).mul_left C).div_const _)

end
end ConformalQFT.Lattice.Shell
