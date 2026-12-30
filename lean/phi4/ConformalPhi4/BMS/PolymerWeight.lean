import ConformalPhi4.BMSActivity
import ConformalPhi4.Num155

/-! 附录 A，Estimate trees：取上一层覆盖时的聚合物权重。 -/

namespace ConformalPhi4.BMS

open Flow Tiling Finset
open scoped ENNReal

/-- `n` 个细块由 `r` 个粗块覆盖。大集时 `n ≤ 9(n-r)`，故 `b^n ≤ l^(n-r)`，
在 `l^(5(n-r))` 中还剩下至少四次幂。 -/
private theorem cover_cost {b l : ℝ} {n r : ℕ} (hb : 1 ≤ b) (hl : b ^ 9 ≤ l)
    (hr : r ≤ n) (hlarge : 8 < n → 9 * r ≤ 8 * n) :
    b ^ n * l ^ (5 * r) ≤ (if 8 < n then b ^ 8 / l ^ 4 else b ^ 8) * l ^ (5 * n) := by
  have hl1 : 1 ≤ l := (one_le_pow₀ hb).trans hl
  have hl0 := zero_lt_one.trans_le hl1
  have hb0 := zero_lt_one.trans_le hb
  split
  next hn =>
    have hs := hlarge hn
    have hcost : b ^ n ≤ l ^ (n - r) := by
      calc
        _ ≤ b ^ (9 * (n - r)) := pow_le_pow_right₀ hb (by omega)
        _ = (b ^ 9) ^ (n - r) := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ l ^ (n - r) * l ^ (5 * r) * l ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity)) (by positivity)
      _ ≤ l ^ (5 * n) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hl1 (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
  next hn =>
    exact mul_le_mul (pow_le_pow_right₀ hb (by omega)) (pow_le_pow_right₀ hl1 (by omega))
      (by positivity) (by positivity)

private theorem cover_exponent {q : ℝ} (p : ℝ) (hq : 0 ≤ q) {n r : ℕ} (hr : r ≤ n) :
    (2 : ℝ) ^ (q * r) ≤ 2 ^ (-p * n) * ((2 : ℝ) ^ (p + q)) ^ n := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show -p * n + (p + q) * n = q * n by ring]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hq)

open Classical in
/-- 附录 A，Estimate trees 的第一个断言。常数与层数和伸缩因子无关。 -/
theorem polymerWeight_cover (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ {L i : ℕ}, Odd L → L₀ ≤ L →
      ∀ {X : Finset Blk}, IsPoly L i X →
        polymerWeight L q (X.image (up (L := L))) ≤
          ENNReal.ofReal (if 8 < X.card then C / (L : ℝ) ^ 4 else C) * polymerWeight L (-p) X := by
  let b := (2 : ℝ) ^ (p + q)
  have hb : 1 ≤ b := Real.one_le_rpow one_le_two (add_nonneg hp hq)
  obtain ⟨N, hN⟩ := exists_nat_ge (b ^ 9)
  refine ⟨b ^ 8, zero_lt_one.trans_le (one_le_pow₀ hb), max 180 N, by omega, ?_⟩
  intro L i hodd hL X hX
  obtain ⟨h180, hNL⟩ := max_le_iff.mp hL
  have hl : b ^ 9 ≤ (L : ℝ) := hN.trans (by exact_mod_cast hNL)
  have hr : (X.image (up (L := L))).card ≤ X.card := card_image_le
  have hcost := cover_cost hb hl hr (fun hn => clos_up hodd h180 hX.2 hX.1 hn)
  rw [polymerWeight, polymerWeight, ← ENNReal.ofReal_mul' (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_right (cover_exponent p hq hr) (by positivity)) ?_
  rw [mul_assoc, mul_left_comm _ ((2 : ℝ) ^ (-p * X.card))]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

end ConformalPhi4.BMS
