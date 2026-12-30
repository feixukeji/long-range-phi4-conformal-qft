import ConformalQFT.Kinetic

/-! A moment estimate for the mixing weights using only the values of the
generating function at dyadic scales. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology ConformalPhi4

private lemma half_power {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) {n : ℕ}
    (hn : 1 ≤ (n:ℝ) * δ) : (1-δ)^n ≤ 1/2 := by
  have hl : 2 ≤ (1+δ)^n :=
    le_trans (by linarith : 2 ≤ 1+(n:ℝ)*δ) (one_add_mul_le_pow (by linarith) n)
  have h : (1+δ)^n * (1-δ)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hl (pow_nonneg (sub_nonneg.mpr hu) n)]

/-- For `2^k ≤ n+1 < 2^(k+1)`, the difference from the value at one
captures at least half the coefficient. The weighted dyadic sums have
ratio `2^(q-s)`, so every order `0 ≤ q < s` is allowed. -/
lemma walk_weights_moment {s q : ℝ} (hq : 0 ≤ q) (hqs : q < s) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hm : HasSum a (12^s))
    (hexp : ∀ x ∈ Icc (0:ℝ) 12, HasSum (fun n => a n * (1 - x / 12)^(n+1)) (12^s - x^s)) :
    Summable (fun n => a n * ((n+1:ℕ):ℝ)^q) := by
  let D (k : ℕ) := (2:ℝ)^k
  have hD (k) : 1 ≤ D k := one_le_pow₀ one_le_two
  have hp (k) := zero_lt_one.trans_le (hD k)
  let f (u : ℕ × ℕ) := 2 * (2 * D u.1)^q *
    (a u.2 - a u.2 * (1 - (D u.1)⁻¹)^(u.2+1))
  have hf (u : ℕ × ℕ) : 0 ≤ f u := by
    have hd := hp u.1
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (mul_le_of_le_one_right (ha u.2).le ?_))
    exact pow_le_one₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hD _)))
      (sub_le_self _ (by positivity))
  have hrow (k : ℕ) : HasSum (fun n : ℕ => f (k,n))
      (2 * (2:ℝ)^q * 12^s * ((2:ℝ)^(q-s))^k) := by
    have hd := hp k
    have hx : 12 * (D k)⁻¹ ∈ Icc (0:ℝ) 12 :=
      ⟨by positivity, mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ (hD k))⟩
    have h := hm.sub (hexp _ hx)
    rw [sub_sub_cancel] at h
    have he : 2 * (2 * D k)^q * (12 * (D k)⁻¹)^s =
        2 * (2:ℝ)^q * 12^s * ((2:ℝ)^(q-s))^k := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) (inv_nonneg.mpr hd.le), Real.inv_rpow hd.le,
        Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2), Real.rpow_sub hd]
      unfold D
      ring
    rw [← he]
    simpa only [f, mul_div_cancel_left₀ _ (by norm_num : (12:ℝ) ≠ 0)] using
      h.mul_left (2 * (2 * D k)^q)
  have ht : Summable f := by
    refine (summable_prod_of_nonneg hf).mpr ⟨fun k => (hrow k).summable, ?_⟩
    have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hqs)
    exact ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (2 * (2:ℝ)^q * 12^s)).congr fun k => (hrow k).tsum_eq.symm
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n).le (by positivity))
    (fun n => ?_) ht.prod_symm.prod
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show (1:ℝ) ≤ ((n+1:ℕ):ℝ) by
    exact_mod_cast Nat.succ_pos n) (by norm_num : (1:ℝ) < 2)
  have hd := hp k
  have hl : 1 ≤ ((n+1:ℕ):ℝ) * (D k)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hd]
    exact hk
  have hh := half_power (inv_pos.mpr hd) (inv_le_one_of_one_le₀ (hD k)) hl
  have hu : a n ≤ 2 * (a n - a n * (1 - (D k)⁻¹)^(n+1)) := by
    linarith [mul_le_mul_of_nonneg_left hh (ha n).le]
  have hu' : ((n+1:ℕ):ℝ)^q ≤ (2 * D k)^q := by
    rw [pow_succ'] at hk'
    exact Real.rpow_le_rpow (by positivity) hk'.le hq
  refine le_trans ?_ ((ht.prod_symm.prod_factor n).le_tsum k (fun j _ => hf (j,n)))
  refine (mul_le_mul hu hu' (by positivity) ((ha n).le.trans hu)).trans_eq ?_
  simp only [Prod.swap_prod_mk, f]
  ring

end ConformalQFT.Lattice
