import ConformalQFT.ShellErrorProfile
import ConformalQFT.ShellAngle

/-! Approximation of the rescaled period sum by its continuum value.
The nonzero translates and the principal frequency are treated separately. -/

namespace ConformalQFT.Lattice.Shell
open Set MeasureTheory ConformalPhi4
open scoped SchwartzMap

private lemma tail_le {f : ℤ → ℝ} (hf : Summable f) (hn : ∀ j, 0 ≤ f j)
    {ℓ A w : ℝ} (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hw : 0 ≤ w)
    (h : ∀ j : ℤ, j ≠ 0 → f j * w ≤ A * periodWeight ℓ j) :
    |(∑' j, f j) - f 0| * w ≤ A * ∑' j, periodWeight 1 j := by
  let g (j : ℤ) := if j = 0 then 0 else f j
  have hg (j : ℤ) : 0 ≤ g j := by unfold g; split <;> simp [hn]
  have hb (j : ℤ) : g j * w ≤ A * periodWeight ℓ j := by
    by_cases hj : j = 0
    · rw [show g j = 0 by simp [g, hj], zero_mul]
      exact mul_nonneg hA (periodWeight_pos _ _).le
    · simpa only [g, if_neg hj] using h j hj
  have hs := (periodWeight_summable (zero_lt_one.trans_le hℓ)).mul_left A
  have hi := Summable.of_nonneg_of_le (fun j => mul_nonneg (hg j) hw) hb hs
  rw [hf.tsum_eq_add_tsum_ite 0, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg hg),
    ← tsum_mul_right]
  refine (hi.tsum_le_tsum hb hs).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (periodWeight_sum_le hℓ) hA

/-- At `j ≠ 0`, two extra powers of `1 + 2ℓ|ξⱼ|` absorb `ℓ²` while
the full summable period weight remains available. -/
lemma scaled_tail_error (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone, ∀ t : ℝ,
      |slice F ℓ (symbol p) (t/ℓ) - F (ℓ * radius (symbol p) (t/ℓ) 0)^2| *
        ((1+ℓ*‖p‖)^m * (1+t^2)) ≤ C * ℓ⁻¹^2 := by
  obtain ⟨C, hc, h⟩ := slice_term_decay F (m+2)
  refine ⟨C * (∑' j, periodWeight 1 j), mul_pos hc (periodWeight_sum_pos one_pos),
    fun ℓ hℓ p hp t => ?_⟩
  have hl := zero_lt_one.trans_le hℓ
  rw [slice, mul_right_comm C]
  refine tail_le (slice_summable F hl (symbol p) (t/ℓ)) (fun _ => sq_nonneg _)
    hℓ (by positivity) (by positivity) fun j hj => ?_
  let v := 2 * |freq (symbol p) j|
  have hv : ‖p‖ ≤ v := norm_le_two_freq hp j
  have hv' : 1 ≤ v := by
    have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    unfold v
    linarith [freq_ge_int (symbol p) j]
  have hw : (1+ℓ*‖p‖)^m * ℓ^2 ≤ (1+ℓ*v)^(m+2) := by
    have hu : ℓ ≤ 1+ℓ*v := (le_mul_of_one_le_right hl.le hv').trans
      (le_add_of_nonneg_left zero_le_one)
    rw [pow_add]
    gcongr
  have hb := h ℓ hl (symbol p) (t/ℓ) v (zero_le_one.trans hv') j le_rfl
  rw [mul_div_cancel₀ _ hl.ne', le_div_iff₀ (by positivity)] at hb
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = F (ℓ * radius (symbol p) (t/ℓ) j)^2 * ((1+ℓ*‖p‖)^m * ℓ^2) * (1+t^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
      (by positivity)).trans hb

private lemma scaled_radius_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) {p : R3} (hp : p ∈ zone) (t : ℝ) :
    ℓ * ‖p‖ ≤ 2 * (ℓ * radius (symbol p) (t/ℓ) 0) ∧ t ≤ ℓ * radius (symbol p) (t/ℓ) 0 := by
  constructor
  · rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_le_two_freq hp 0).trans
      (mul_le_mul_of_nonneg_left (freq_le_radius _ _ _) (by norm_num))) hℓ.le
  · have h := (le_abs_self (t/ℓ)).trans (eta_le_radius (symbol p) (t/ℓ) 0)
    simpa only [mul_div_cancel₀ _ hℓ.ne'] using mul_le_mul_of_nonneg_left h hℓ.le

/-- Three powers of rapid decay of the derivative absorb the cubic
frequency error, including at zero momentum. -/
lemma scaled_principal_error (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone, ∀ t ≥ (0:ℝ),
      |F (ℓ * radius (symbol p) (t/ℓ) 0)^2 - F (radial (ℓ*‖p‖) t)^2| *
        ((1+ℓ*‖p‖)^m * (1+t^2)) ≤ C * ℓ⁻¹^2 := by
  obtain ⟨C, hc, h⟩ := profile_sq_lipschitz F (m+3)
  obtain ⟨D, hd, he⟩ := scaled_angle_error
  refine ⟨C*D, by positivity, fun ℓ hℓ p hp t ht => ?_⟩
  have hl := zero_lt_one.trans_le hℓ
  let r := ℓ * ‖p‖
  let x := ℓ * radius (symbol p) (t/ℓ) 0
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨hx, htx⟩ := scaled_radius_bounds hl hp t
  obtain ⟨hy, hty⟩ := radial_bounds r t
  have hb := h r hr t ht x (radial r t) hx htx hy hty
  have ha : |x - radial r t| ≤ D * ℓ⁻¹^2 * r^3 := he ℓ hℓ p hp t
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+r)^3)
  calc
    _ = |F x^2 - F (radial r t)^2| * ((1+r)^(m+3) * (1+t^2)) := by
      rw [pow_add]; unfold x r; ring
    _ ≤ C * (D * ℓ⁻¹^2 * r^3) := hb.trans (mul_le_mul_of_nonneg_left ha hc.le)
    _ ≤ C * (D * ℓ⁻¹^2 * (1+r)^3) := by gcongr; linarith
    _ = _ := by ring

lemma scaled_slice_error (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone, ∀ t ≥ (0:ℝ),
      |slice F ℓ (symbol p) (t/ℓ) - F (radial (ℓ*‖p‖) t)^2| *
        ((1+ℓ*‖p‖)^m * (1+t^2)) ≤ C * ℓ⁻¹^2 := by
  obtain ⟨C, hc, h⟩ := scaled_tail_error F m
  obtain ⟨D, hd, he⟩ := scaled_principal_error F m
  refine ⟨C+D, by positivity, fun ℓ hℓ p hp t ht => ?_⟩
  have hl := zero_lt_one.trans_le hℓ
  refine (mul_le_mul_of_nonneg_right
    (abs_sub_le _ (F (ℓ * radius (symbol p) (t/ℓ) 0)^2) _) (by positivity)).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (h ℓ hℓ p hp t) (he ℓ hℓ p hp t ht)

end ConformalQFT.Lattice.Shell
