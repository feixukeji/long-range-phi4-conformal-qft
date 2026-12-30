/-
自举的数值：三步的指数 0.76 → 0.55 → 0.30。`X` 是区域的大小，`K` 是全部常数的上界。
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Topology

namespace ConformalPhi4

namespace NumB

lemma pw_ev {a b : ℝ} (h : a < b) (C : ℝ) : ∀ᶠ X : ℝ in atTop, C * X ^ a ≤ X ^ b := by
  have h1 := (tendsto_rpow_neg_atTop (show 0 < b - a by linarith)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with X h2 h3
  have h4 : X ^ (-(b - a)) * X ^ b = X ^ a := by rw [← Real.rpow_add h3]; congr 1; ring
  calc C * X ^ a = C * X ^ (-(b - a)) * X ^ b := by rw [← h4]; ring
    _ ≤ 1 * X ^ b := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h3.le _)
    _ = _ := one_mul _

lemma lg_ev {s : ℝ} (hs : 0 < s) (C : ℝ) : ∀ᶠ X : ℝ in atTop, C * Real.log X ≤ X ^ s := by
  have h1 := ((isLittleO_log_rpow_atTop hs).const_mul_left C).bound one_pos
  filter_upwards [h1, eventually_gt_atTop 0] with X h2 h3
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h3.le _)] at h2
  exact (le_abs_self _).trans h2

lemma ex_ev (C a c' : ℝ) {q c p : ℝ} (hc : 0 < c) (hq : q < p) (hp : 0 < p) : ∀ᶠ X : ℝ in atTop, C * X ^ a * Real.exp (c' * X ^ q) * Real.exp (-(c * X ^ p)) ≤ 1 := by
  have hp2 : 0 < p / 2 := by linarith
  filter_upwards [lg_ev hp2 (a + 1), pw_ev hq (4 * c' / c), pw_ev (show p / 2 < p by linarith) (4 / c), eventually_ge_atTop C, eventually_gt_atTop 0] with X h1 h2 h3 h4 h5
  have e1 : C * X ^ a ≤ Real.exp (X ^ (p / 2)) := by
    calc C * X ^ a ≤ X * X ^ a := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h5.le _)
      _ = X ^ (a + 1) := by rw [Real.rpow_add h5, Real.rpow_one]; ring
      _ = Real.exp ((a + 1) * Real.log X) := by rw [Real.rpow_def_of_pos h5]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 h1
  have h6 : c' * X ^ q ≤ c / 4 * X ^ p := by
    calc c' * X ^ q = c / 4 * (4 * c' / c * X ^ q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h7 : X ^ (p / 2) ≤ c / 4 * X ^ p := by
    calc X ^ (p / 2) = c / 4 * (4 / c * X ^ (p / 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h8 : 0 ≤ c * X ^ p := mul_nonneg hc.le (Real.rpow_nonneg h5.le _)
  calc _ ≤ Real.exp (X ^ (p / 2)) * Real.exp (c' * X ^ q) * Real.exp (-(c * X ^ p)) := by gcongr
    _ = Real.exp (X ^ (p / 2) + c' * X ^ q + -(c * X ^ p)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- 需要的全部不等式。 -/
structure NF (K X : ℝ) : Prop where
  f1 : 1000 ≤ X
  mar : 2 * X ^ (0.002 : ℝ) * (X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ)) ≤ X / 100
  lg : Real.log X ≤ X ^ (0.01 : ℝ)
  θ : Real.exp (-(X ^ (0.002 : ℝ) / K)) * (K * X ^ 3 + K * X ^ 4) ≤ 1
  B0 : 4 * K * (3 + 4 * 247 ^ 3 * X ^ (0.01 : ℝ) + K * X ^ (1.9926 : ℝ)) ≤ X ^ (2.12 : ℝ)
  B1 : 4 * K * (3 + 4 * 247 ^ 3 * X ^ (0.01 : ℝ) + K * X ^ (1.0728 : ℝ)) ≤ X ^ (1.12 : ℝ)
  d : K * X ^ (0.76 : ℝ) ≤ X ^ (0.99 : ℝ)
  T0a : K * X ^ (3.02 : ℝ) ≤ X ^ (3.04 : ℝ)
  T0b : K ^ 7 * X ^ (3.02 : ℝ) ≤ X ^ (5.32 : ℝ)
  T1a : K * X ^ (2.12 : ℝ) ≤ X ^ (2.2 : ℝ)
  T1b : K ^ 7 * ((1 + K * (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ)) ^ 2 * X ^ (2.12 : ℝ)) ≤ X ^ (3.85 : ℝ)
  T2a : K * X ^ (1.12 : ℝ) ≤ X ^ (1.2 : ℝ)
  T2b : K ^ 7 * ((1 + K * (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ)) ^ 2 * X ^ (1.12 : ℝ)) ≤ X ^ (2.1 : ℝ)
  G : K * X ^ 4 * (4 * K ^ 2 * Real.exp (K * X ^ 3) * Real.exp (-(X ^ 4 / (4 * K)))) ≤ Real.exp (-X) / 2
  P0 : K * X ^ 4 * (X ^ 8 * (2 * K * Real.exp (K * X ^ 3) * Real.exp (-(X ^ (3.02 : ℝ) / (2 * K))))) ≤ Real.exp (-X) / 2
  P1 : K * X ^ 4 * (X ^ 8 * (((2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) + 1) * max (Real.exp (-X)) (Real.exp (-(X ^ (1.06 : ℝ) / (2 * K)))))) ≤ Real.exp (-X ^ (0.9 : ℝ)) / 2
  P2 : K * X ^ 4 * (X ^ 8 * (((2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) + 1) * max (Real.exp (-X ^ (0.9 : ℝ))) (Real.exp (-(X ^ (0.56 : ℝ) / (2 * K)))))) ≤ Real.exp (-X ^ (0.5 : ℝ)) / 2
  fin : K * X ^ (-0.0222 : ℝ) ≤ 1

/-- 指数的一般形式。 -/
lemma exg (A a c' : ℝ) {q c p b' s : ℝ} (hc : 0 < c) (hq : q < p) (hs : s < p) (hp : 0 < p) (hs0 : 0 ≤ s) (hb : 0 ≤ b') (hq0 : 0 ≤ q) (hc' : 0 ≤ c') :
    ∀ᶠ X : ℝ in atTop, A * X ^ a * (Real.exp (c' * X ^ q) * Real.exp (-(c * X ^ p))) ≤ Real.exp (-(b' * X ^ s)) := by
  have hm : max q s < p := max_lt hq hs
  filter_upwards [ex_ev A a (c' + b') hc hm hp, eventually_ge_atTop 1] with X h1 h2
  have h3 : X ^ q ≤ X ^ max q s := Real.rpow_le_rpow_of_exponent_le h2 (le_max_left _ _)
  have h4 : X ^ s ≤ X ^ max q s := Real.rpow_le_rpow_of_exponent_le h2 (le_max_right _ _)
  have h5 := mul_le_mul_of_nonneg_left h3 hc'
  have h6 := mul_le_mul_of_nonneg_left h4 hb
  have hX : 0 < X := by linarith
  rcases le_or_gt A 0 with hA | hA
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hA (Real.rpow_nonneg hX.le _)) (by positivity)).trans (Real.exp_pos _).le
  rw [Real.exp_neg (b' * X ^ s), ← one_div, le_div_iff₀ (Real.exp_pos _)]
  have h7 : 0 ≤ A * X ^ a := by positivity
  calc _ = A * X ^ a * Real.exp (c' * X ^ q + b' * X ^ s) * Real.exp (-(c * X ^ p)) := by rw [Real.exp_add]; ring
    _ ≤ A * X ^ a * Real.exp ((c' + b') * X ^ max q s) * Real.exp (-(c * X ^ p)) := by
        have : Real.exp (c' * X ^ q + b' * X ^ s) ≤ Real.exp ((c' + b') * X ^ max q s) := Real.exp_le_exp.2 (by linarith)
        gcongr
    _ ≤ 1 := h1

lemma ev_theta {K : ℝ} (hK : 2 ≤ K) : ∀ᶠ X : ℝ in atTop, Real.exp (-(X ^ (0.002 : ℝ) / K)) * (K * X ^ 3 + K * X ^ 4) ≤ 1 := by
  filter_upwards [ex_ev (2 * K) 4 0 (show 0 < K⁻¹ by positivity) (show (0 : ℝ) < 0.002 by norm_num) (by norm_num), eventually_ge_atTop 1] with X h1 h2
  rw [zero_mul, Real.exp_zero, mul_one] at h1
  have e : X ^ (4 : ℝ) = X ^ 4 := by exact_mod_cast Real.rpow_natCast X 4
  rw [e] at h1
  have h3 : K * X ^ 3 ≤ K * X ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (by norm_num)) (by linarith)
  have h4 : X ^ (0.002 : ℝ) / K = K⁻¹ * X ^ (0.002 : ℝ) := by ring
  rw [h4]
  have h5 := Real.exp_pos (-(K⁻¹ * X ^ (0.002 : ℝ)))
  nlinarith

lemma ev_B {K a b : ℝ} (h0 : 0 < a) (h1 : a < b) (h2 : 0.01 < b) : ∀ᶠ X : ℝ in atTop, 4 * K * (3 + 4 * 247 ^ 3 * X ^ (0.01 : ℝ) + K * X ^ a) ≤ X ^ b := by
  filter_upwards [pw_ev (h0.trans h1) (3 * (4 * K * 3)), pw_ev h2 (3 * (4 * K * (4 * 247 ^ 3))), pw_ev h1 (3 * (4 * K * K))] with X h3 h4 h5
  rw [Real.rpow_zero] at h3
  linarith

lemma ev_T {K b c : ℝ} (hK : 0 ≤ K) (h : b + 0.02 < c) : ∀ᶠ X : ℝ in atTop, K ^ 7 * ((1 + K * (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ)) ^ 2 * X ^ b) ≤ X ^ c := by
  filter_upwards [pw_ev h (K ^ 7 * (1 + K * (2 * K + 1) ^ 3) ^ 2), eventually_ge_atTop 1] with X h1 h2
  have hX : 0 < X := by linarith
  have h3 : 1 ≤ X ^ (0.01 : ℝ) := Real.one_le_rpow h2 (by norm_num)
  have h4 : 1 + K * (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) ≤ (1 + K * (2 * K + 1) ^ 3) * X ^ (0.01 : ℝ) := by linarith
  have h5 : (1 + K * (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ)) ^ 2 ≤ ((1 + K * (2 * K + 1) ^ 3) * X ^ (0.01 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have h6 : (X ^ (0.01 : ℝ)) ^ 2 * X ^ b = X ^ (b + 0.02) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]; congr 1; norm_num; ring
  calc _ ≤ K ^ 7 * (((1 + K * (2 * K + 1) ^ 3) * X ^ (0.01 : ℝ)) ^ 2 * X ^ b) := by gcongr
    _ = K ^ 7 * (1 + K * (2 * K + 1) ^ 3) ^ 2 * ((X ^ (0.01 : ℝ)) ^ 2 * X ^ b) := by ring
    _ = K ^ 7 * (1 + K * (2 * K + 1) ^ 3) ^ 2 * X ^ (b + 0.02) := by rw [h6]
    _ ≤ _ := h1

lemma ev_mar {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ X : ℝ in atTop, 2 * X ^ (0.002 : ℝ) * (X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ)) ≤ X / 100 := by
  filter_upwards [pw_ev (show (0.992 : ℝ) < 1 by norm_num) (100 * (2 * (2 + 7 * K + 2 * K ^ 2))), eventually_ge_atTop 1] with X h1 h2
  have hX : 0 < X := by linarith
  rw [Real.rpow_one] at h1
  have a1 : X ^ (0.76 : ℝ) ≤ X ^ (0.99 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
  have a2 : X ^ (0.762 : ℝ) ≤ X ^ (0.99 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
  have a3 : 1 ≤ X ^ (0.99 : ℝ) := Real.one_le_rpow h2 (by norm_num)
  have a4 : X ^ (0.002 : ℝ) * X ^ (0.99 : ℝ) = X ^ (0.992 : ℝ) := by rw [← Real.rpow_add hX]; norm_num
  have a5 : 0 ≤ X ^ (0.002 : ℝ) := by positivity
  have a6 : X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ) ≤ (2 + 7 * K + 2 * K ^ 2) * X ^ (0.99 : ℝ) := by
    have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 7 * K)
    have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * K ^ 2)
    linarith
  calc _ ≤ 2 * X ^ (0.002 : ℝ) * ((2 + 7 * K + 2 * K ^ 2) * X ^ (0.99 : ℝ)) := by gcongr
    _ = 2 * (2 + 7 * K + 2 * K ^ 2) * X ^ (0.992 : ℝ) := by rw [← a4]; ring
    _ ≤ _ := by linarith

lemma ev_G {K : ℝ} (hK : 2 ≤ K) : ∀ᶠ X : ℝ in atTop, K * X ^ 4 * (4 * K ^ 2 * Real.exp (K * X ^ 3) * Real.exp (-(X ^ 4 / (4 * K)))) ≤ Real.exp (-X) / 2 := by
  filter_upwards [exg (2 * (4 * K ^ 3)) 4 K (q := 3) (c := (4 * K)⁻¹) (p := 4) (b' := 1) (s := 1) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)] with X h1
  have e4 : X ^ (4 : ℝ) = X ^ 4 := by exact_mod_cast Real.rpow_natCast X 4
  have e3 : X ^ (3 : ℝ) = X ^ 3 := by exact_mod_cast Real.rpow_natCast X 3
  rw [e4, e3, Real.rpow_one, one_mul, show (4 * K)⁻¹ * X ^ 4 = X ^ 4 / (4 * K) by ring] at h1
  linarith

lemma ev_P0 {K : ℝ} (hK : 2 ≤ K) : ∀ᶠ X : ℝ in atTop, K * X ^ 4 * (X ^ 8 * (2 * K * Real.exp (K * X ^ 3) * Real.exp (-(X ^ (3.02 : ℝ) / (2 * K))))) ≤ Real.exp (-X) / 2 := by
  filter_upwards [exg (4 * K ^ 2) 12 K (q := 3) (c := (2 * K)⁻¹) (p := 3.02) (b' := 1) (s := 1) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)] with X h1
  have e4 : X ^ (12 : ℝ) = X ^ 12 := by exact_mod_cast Real.rpow_natCast X 12
  have e3 : X ^ (3 : ℝ) = X ^ 3 := by exact_mod_cast Real.rpow_natCast X 3
  rw [e4, e3, Real.rpow_one, one_mul, show (2 * K)⁻¹ * X ^ (3.02 : ℝ) = X ^ (3.02 : ℝ) / (2 * K) by ring] at h1
  have e : K * X ^ 4 * (X ^ 8 * (2 * K * Real.exp (K * X ^ 3) * Real.exp (-(X ^ (3.02 : ℝ) / (2 * K))))) = 4 * K ^ 2 * X ^ 12 * (Real.exp (K * X ^ 3) * Real.exp (-(X ^ (3.02 : ℝ) / (2 * K)))) / 2 := by ring
  rw [e]; linarith

lemma ev_P {K p₁ p₂ s : ℝ} (hK : 2 ≤ K) (hs : 0 ≤ s) (h1 : s < p₁) (h2 : s < p₂) :
    ∀ᶠ X : ℝ in atTop, K * X ^ 4 * (X ^ 8 * (((2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) + 1) * max (Real.exp (-X ^ p₁)) (Real.exp (-(X ^ p₂ / (2 * K)))))) ≤ Real.exp (-X ^ s) / 2 := by
  set A := 2 * K * ((2 * K + 1) ^ 3 + 1) with hA
  filter_upwards [exg A 13 0 (q := 0) (c := 1) (p := p₁) (b' := 1) (s := s) (by norm_num) (by linarith) h1 (by linarith) hs (by norm_num) le_rfl le_rfl,
    exg A 13 0 (q := 0) (c := (2 * K)⁻¹) (p := p₂) (b' := 1) (s := s) (by positivity) (by linarith) h2 (by linarith) hs (by norm_num) le_rfl le_rfl, eventually_ge_atTop 1] with X h3 h4 h5
  have hX : 0 < X := by linarith
  have e4 : X ^ (13 : ℝ) = X ^ 13 := by exact_mod_cast Real.rpow_natCast X 13
  rw [e4, zero_mul, Real.exp_zero, one_mul, one_mul, one_mul] at h3
  rw [e4, zero_mul, Real.exp_zero, one_mul, one_mul, show (2 * K)⁻¹ * X ^ p₂ = X ^ p₂ / (2 * K) by ring] at h4
  have h6 : A * X ^ 13 * max (Real.exp (-X ^ p₁)) (Real.exp (-(X ^ p₂ / (2 * K)))) ≤ Real.exp (-X ^ s) := by
    rcases max_cases (Real.exp (-X ^ p₁)) (Real.exp (-(X ^ p₂ / (2 * K)))) with h | h
    · rw [h.1]; exact h3
    · rw [h.1]; exact h4
  have h7 : X ^ (0.01 : ℝ) ≤ X := by
    calc X ^ (0.01 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
      _ = X := Real.rpow_one X
  have h8 : (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) + 1 ≤ ((2 * K + 1) ^ 3 + 1) * X := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (2 * K + 1) ^ 3)
    linarith
  set Mx := max (Real.exp (-X ^ p₁)) (Real.exp (-(X ^ p₂ / (2 * K)))) with hMx
  have hM0 : 0 ≤ Mx := (Real.exp_pos _).le.trans (le_max_left _ _)
  calc _ ≤ K * X ^ 4 * (X ^ 8 * (((2 * K + 1) ^ 3 + 1) * X * Mx)) := by gcongr
    _ = A * X ^ 13 * Mx / 2 := by rw [hA]; ring
    _ ≤ _ := by linarith

/-- **`X` 充分大时全部不等式成立。** -/
theorem nf_ev {K : ℝ} (hK : 2 ≤ K) : ∀ᶠ X : ℝ in atTop, NF K X := by
  have hK0 : 0 ≤ K := by linarith
  have hP1 := ev_P (p₁ := 1) (p₂ := 1.06) (s := 0.9) hK (by norm_num) (by norm_num) (by norm_num)
  have hP2 := ev_P (p₁ := 0.9) (p₂ := 0.56) (s := 0.5) hK (by norm_num) (by norm_num) (by norm_num)
  have h1 := eventually_ge_atTop (1000 : ℝ)
  have hfin := pw_ev (show (-0.0222 : ℝ) < 0 by norm_num) K
  filter_upwards [h1, ev_mar hK0, lg_ev (show (0 : ℝ) < 0.01 by norm_num) 1, ev_theta hK, ev_B (K := K) (a := 1.9926) (b := 2.12) (by norm_num) (by norm_num) (by norm_num),
    ev_B (K := K) (a := 1.0728) (b := 1.12) (by norm_num) (by norm_num) (by norm_num), pw_ev (show (0.76 : ℝ) < 0.99 by norm_num) K, pw_ev (show (3.02 : ℝ) < 3.04 by norm_num) K,
    pw_ev (show (3.02 : ℝ) < 5.32 by norm_num) (K ^ 7), pw_ev (show (2.12 : ℝ) < 2.2 by norm_num) K, ev_T (b := 2.12) (c := 3.85) hK0 (by norm_num), pw_ev (show (1.12 : ℝ) < 1.2 by norm_num) K,
    ev_T (b := 1.12) (c := 2.1) hK0 (by norm_num), ev_G hK, ev_P0 hK, hP1, hP2, hfin] with X a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
  rw [one_mul] at a3
  rw [Real.rpow_one] at a16
  rw [Real.rpow_zero] at a18
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩

end NumB

end ConformalPhi4
