import ConformalQFT.MeshRadius
import ConformalPhi4.BMSBudget

/-! Remainder estimates when the comparison scale changes from `e` to
`e*r`. The two nonlinear errors gain `ηB`, and the cross term gains
one quarter of a power before multiplication by the field bound. -/

namespace ConformalQFT.Lattice.Moving
open Set Filter Topology ConformalPhi4 BMS
open scoped ENNReal

private lemma small_error {H : ℝ} (hH : 0 < H) (C : ℝ) {p a : ℝ} (ha : 0 ≤ a) (hp : a < p) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ e : ℝ, b/H ≤ e → C*b^p ≤ 1/2048 * e^a := by
  filter_upwards [self_mem_nhdsWithin, eventually_power_le C
    (by positivity : 0 < 1/2048 * (H⁻¹)^a) hp] with b hb h
  have hb₀ : 0 < b := hb
  intro e he
  rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hH.le) hb₀.le, ← div_eq_inv_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he ha) (by norm_num))

private lemma ratio_lower {r a : ℝ} (hr : 3/4 ≤ r) (ha : a ∈ Icc (0:ℝ) 3) :
    1/4 ≤ r^a := by
  calc
    _ ≤ (3/4:ℝ)^((3:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_num
    _ ≤ (3/4:ℝ)^a := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by simpa using ha.2)
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hr ha.1

set_option maxHeartbeats 1000000 in
theorem rem_budget {H C : ℝ} (hH : 1 ≤ H) (hC : 0 < C) :
    ∃ b₀ > (0:ℝ), ∀ {b e r q : ℝ}, b ∈ Ioc 0 b₀ → b/H ≤ e → e ≤ H*b →
    r ∈ Icc (3/4:ℝ) (5/4) → 0 ≤ q → q ≤ 1/65536 →
    ∀ {s t : ℝ≥0∞}, s ≤ ENNReal.ofReal (2*e^(rB-2)) → t ≤ ENNReal.ofReal (2*e^rB) →
    ENNReal.ofReal (max 1 (r^(-(↑(10:ℕ):ℝ)/4))) *
      (ENNReal.ofReal q*s + ENNReal.ofReal (C*b^(3/4:ℝ))) ≤ ENNReal.ofReal (1/64*(e*r)^(rB-2)) ∧
    ENNReal.ofReal q*(t + ENNReal.ofReal (C*b^(9/4:ℝ))*s) + ENNReal.ofReal (C*b^(11/4:ℝ)) ≤
      ENNReal.ofReal (1/64*(e*r)^rB) := by
  have hp := zero_lt_one.trans_le hH
  have ha : rB-2 ∈ Icc (0:ℝ) 3 := by constructor <;> norm_num [rB, ηB]
  have hz : rB ∈ Icc (0:ℝ) 3 := by constructor <;> norm_num [rB, ηB]
  have hfield := small_error hp C ha.1 (by norm_num [rB, ηB] : rB-2 < 3/4)
  have hcross := small_error hp C zero_le_two (by norm_num : (2:ℝ) < 9/4)
  have hzero := small_error hp C hz.1 (by norm_num [rB, ηB] : rB < 11/4)
  obtain ⟨b₀, hb₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hfield.and (hcross.and hzero))
  refine ⟨b₀, hb₀, ?_⟩
  intro b e r q hb he _ hr hq hq' s t hs ht
  have hb' := hb.1
  have he' := (div_pos hb' hp).trans_le he
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  obtain ⟨hf, hx, h₀⟩ := hsmall hb
  have hnext {a : ℝ} (h : a ∈ Icc (0:ℝ) 3) : e^a * (1/4) ≤ (e*r)^a := by
    rw [Real.mul_rpow he'.le hr'.le]
    exact mul_le_mul_of_nonneg_left (ratio_lower hr.1 h) (by positivity)
  constructor
  · have hm : max 1 (r^(-(↑(10:ℕ):ℝ)/4)) ≤ 4 := by
      refine max_le (by norm_num) ?_
      rw [neg_div, Real.rpow_neg hr'.le, inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [ratio_lower hr.1 (show (↑(10:ℕ):ℝ)/4 ∈ Icc (0:ℝ) 3 by constructor <;> norm_num)]
    refine (mul_le_mul (ENNReal.ofReal_le_ofReal hm)
      (add_le_add (mul_le_mul_of_nonneg_left hs zero_le) le_rfl) zero_le zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4 * (1/65536 * (2*e^(rB-2)) + 1/2048 * e^(rB-2)) := by
        have := hf e he
        gcongr
      _ = (4 * (1/65536 * 2 + 1/2048)) * e^(rB-2) := by ring
      _ ≤ (1/64 * (1/4)) * e^(rB-2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1/64 * (e^(rB-2) * (1/4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnext ha) (by norm_num)
  · have hx' : C*b^(9/4:ℝ) ≤ e^(2:ℝ) :=
      (hx e he).trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    have hmix : C*b^(9/4:ℝ) * (2*e^(rB-2)) ≤ 2*e^rB := by
      refine (mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ 2*e^(rB-2))).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add he', show (2:ℝ)+(rB-2) = rB by ring]
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add ht (mul_le_mul_of_nonneg_left hs zero_le)) zero_le) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C*b^(9/4:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 1/65536 * (2*e^rB + 2*e^rB) + 1/2048 * e^rB := by
        have := h₀ e he
        gcongr
      _ = (1/65536 * 4 + 1/2048) * e^rB := by ring
      _ ≤ (1/64 * (1/4)) * e^rB := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1/64 * (e^rB * (1/4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnext hz) (by norm_num)

end ConformalQFT.Lattice.Moving
