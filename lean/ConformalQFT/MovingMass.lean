import ConformalQFT.MovingCenter
import ConformalPhi4.BMSBudget

/-! The normalized mass error at the new scale, the expansion factor,
and the backward estimate for a bounded mass trajectory. -/

namespace ConformalQFT.Lattice.Moving
open Set Filter Topology ConformalPhi4 BMS

theorem mass_budget {H C : ℝ} (hH : 1 ≤ H) (hC : 0 < C) :
    ∃ b₀ > (0:ℝ), ∀ {b e r : ℝ}, b ∈ Ioc 0 b₀ → b/H ≤ e → r ∈ Icc (3/4:ℝ) (5/4) →
      C*b^2 ≤ 1/64 * (e*r)^(2-ηB) := by
  have hH' := zero_lt_one.trans_le hH
  let a := (3/4)/H
  have ha : 0 < a := by unfold a; positivity
  have hsmall := eventually_power_le 1 (by positivity : 0 < 1/64 * a^(2-ηB) / C)
    (by norm_num [ηB] : 2-ηB < (2:ℝ))
  obtain ⟨b₀,hb₀,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  refine ⟨b₀,hb₀,?_⟩
  intro b e r hb he hr
  have hbase : a*b ≤ e*r := by
    rw [show a*b = b/H * (3/4) by unfold a; ring]
    exact mul_le_mul he hr.1 (by norm_num) ((div_pos hb.1 hH').trans_le he).le
  have h : 1 * b^(2:ℝ) ≤ 1/64 * a^(2-ηB) / C * b^(2-ηB) := hbound hb
  rw [one_mul, Real.rpow_two, div_mul_eq_mul_div] at h
  refine ((le_div_iff₀' hC).mp h).trans ?_
  rw [mul_assoc, ← Real.mul_rpow ha.le hb.1.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg ha.le hb.1.le) hbase (by norm_num [ηB])) (by norm_num)

theorem mass_factor {L ε r : ℝ} (hl : 180 ≤ L) (he : ε ∈ Ioc (0:ℝ) (1/5))
    (hr : r ∈ Icc (3/4:ℝ) (5/4)) :
    L^((3+ε)/2) / r^(2-ηB) ∈ Icc (4:ℝ) (2*L^2) := by
  have hL : 1 ≤ L := by linarith
  have hp : 0 ≤ 2-ηB := by norm_num [ηB]
  have hp' : 2-ηB ≤ 2 := by norm_num [ηB]
  have hlo : 1/2 ≤ r^(2-ηB) := by
    calc
      _ ≤ (3/4:ℝ)^(2:ℝ) := by rw [Real.rpow_two]; norm_num
      _ ≤ (3/4:ℝ)^(2-ηB) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp'
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hr.1 hp
  have hhi : r^(2-ηB) ≤ 2 := by
    calc
      _ ≤ (5/4:ℝ)^(2-ηB) := Real.rpow_le_rpow (by linarith [hr.1]) hr.2 hp
      _ ≤ (5/4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
      _ ≤ _ := by rw [Real.rpow_two]; norm_num
  have hpos : 0 < r^(2-ηB) := lt_of_lt_of_le (by norm_num) hlo
  constructor
  · rw [le_div_iff₀ hpos]
    refine (show 4*r^(2-ηB) ≤ L by linarith only [hl,hhi]).trans ?_
    exact (Real.rpow_one L).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [he.1]))
  · rw [div_le_iff₀ hpos]
    refine ((Real.rpow_le_rpow_of_exponent_le hL
      (by linarith only [he.2] : (3+ε)/2 ≤ 2)).trans_eq (Real.rpow_two L)).trans ?_
    calc
      _ = 2*L^2 * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

theorem mass_backward {x m : ℕ → ℝ} {C «λ₀» : ℝ} (hC : 0 < C) («hλ» : 8 ≤ «λ₀»)
    (hx : ∀ k, 0 < x k) (hr : ∀ k, x (k+1) ≤ 2*x k) (hm : ∀ k, |m k| ≤ 1)
    (hstep : ∀ k, |m (k+1) - «λ₀»*m k| ≤ C * (x k)^2) : ∀ k, |m k| ≤ C * (x k)^2 := by
  have hp : 0 < «λ₀» := by linarith
  have hrec (k : ℕ) : «λ₀» * |m k| ≤ |m (k+1)| + C * (x k)^2 := by
    have h := abs_sub (m (k+1)) (m (k+1) - «λ₀»*m k)
    rw [sub_sub_cancel, abs_mul, abs_of_pos hp] at h
    exact h.trans (add_le_add le_rfl (hstep k))
  have bound (j k : ℕ) : |m k| ≤ C * (x k)^2 + («λ₀»⁻¹)^j := by
    induction j generalizing k with
    | zero =>
      rw [pow_zero]
      exact (hm k).trans (le_add_of_nonneg_left (by positivity))
    | succ j ih =>
      have hnext := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hx (k+1)).le (hr k) 2) hC.le
      have hgain := mul_le_mul_of_nonneg_right (show 5 ≤ «λ₀» by linarith)
        (mul_nonneg hC.le (sq_nonneg (x k)))
      apply le_of_mul_le_mul_left _ hp
      rw [mul_add, pow_succ' _ j, ← mul_assoc «λ₀» «λ₀»⁻¹, mul_inv_cancel₀ hp.ne', one_mul]
      linarith only [hrec k, ih (k+1), hnext, hgain]
  intro k
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ (by linarith : 1 < «λ₀»))
  simpa only [add_zero] using ge_of_tendsto' (ht.const_add (C * (x k)^2)) (fun j => bound j k)

end ConformalQFT.Lattice.Moving
