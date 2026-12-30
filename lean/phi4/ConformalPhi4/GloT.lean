/-
由概率的尾得到四次矩的尾。
-/
import ConformalPhi4.GloS

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- `(x+1)^6 e^{-a x²/2}` 有界。 -/
lemma poly_g {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (x + 1) ^ 6 * Real.exp (-(a * x ^ 2 / 2)) ≤ C := by
  -- `e^{y} ≥ y^3/6`
  refine ⟨64 + 64 * (48 / a ^ 3), by positivity, fun x hx => ?_⟩
  have h1 : 0 < Real.exp (-(a * x ^ 2 / 2)) := Real.exp_pos _
  have h2 : Real.exp (-(a * x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ a * x ^ 2 / 2 := by positivity
                                                                         linarith)
  have h3 : (x + 1) ^ 6 ≤ 64 + 64 * x ^ 6 := by
    rcases le_total x 1 with h | h
    · calc (x + 1) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
        _ ≤ _ := by have : 0 ≤ x ^ 6 := by positivity
                    norm_num; linarith
    · calc (x + 1) ^ 6 ≤ (2 * x) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
        _ = 64 * x ^ 6 := by ring
        _ ≤ _ := by linarith
  have h4 : x ^ 6 * Real.exp (-(a * x ^ 2 / 2)) ≤ 48 / a ^ 3 := by
    have h5 := Real.pow_div_factorial_le_exp (a * x ^ 2 / 2) (by positivity) 3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h6 : (a * x ^ 2 / 2) ^ 3 / (Nat.factorial 3 : ℝ) = x ^ 6 * a ^ 3 / 48 := by norm_num [Nat.factorial]; ring
    rw [h6] at h5; linarith
  calc _ ≤ (64 + 64 * x ^ 6) * Real.exp (-(a * x ^ 2 / 2)) := mul_le_mul_of_nonneg_right h3 h1.le
    _ = 64 * Real.exp (-(a * x ^ 2 / 2)) + 64 * (x ^ 6 * Real.exp (-(a * x ^ 2 / 2))) := by ring
    _ ≤ _ := by linarith

/-- 上面的常数。 -/
noncomputable def Cg6 {a : ℝ} (ha : 0 < a) : ℝ := (poly_g ha).choose

lemma Cg6_pos {a : ℝ} (ha : 0 < a) : 0 < Cg6 ha := (poly_g ha).choose_spec.1

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {O : m.Om → ℝ} {T p : ℝ}

/-- 大值部分的四次矩：Gauss 尾。 -/
theorem four_g (hO : Ob O) {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (h : ∀ T, 0 ≤ T → pA v {u | T < O u} ≤ K * Real.exp (-(a * T ^ 2))) {M : ℝ} (hM : 0 ≤ M) :
    ∫⁻ u in {u | M < O u}, ENNReal.ofReal (O u ^ 4) * m.WW₀ v u ∂m.P ≤ ENNReal.ofReal (2 * Cg6 ha * K * Real.exp (-(a * M ^ 2 / 2)) * Zc v) := by
  obtain ⟨hC, hpg⟩ := (poly_g ha).choose_spec
  change 0 < Cg6 ha at hC
  have hZ := Zc_pos v
  have hms : ∀ T, MeasurableSet {u | T < O u} := fun T => measurableSet_lt measurable_const hO.meas
  have hW := (m.WW₀_gw v).meas
  have h1 : ∀ u ∈ {u | M < O u}, ENNReal.ofReal (O u ^ 4) * m.WW₀ v u ≤ ∑' n : ℕ, ({u | M + n < O u}.indicator (fun u => ENNReal.ofReal ((M + n + 1) ^ 4) * m.WW₀ v u) u) := fun u hu => by
    have hu' : M < O u := hu
    -- 取 n 使 M+n < O ≤ M+n+1
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, M + n < O u ∧ O u ≤ M + n + 1 := by
      have h2 : ∃ k : ℕ, O u ≤ M + k + 1 := by
        obtain ⟨k, hk⟩ := exists_nat_ge (O u); exact ⟨k, by linarith⟩
      refine ⟨Nat.find h2, ?_, Nat.find_spec h2⟩
      rcases Nat.eq_zero_or_pos (Nat.find h2) with h3 | h3
      · rw [h3]; simpa using hu'
      · have h4 := Nat.find_min h2 (Nat.sub_lt h3 one_pos)
        have h5 : ((Nat.find h2 - 1 : ℕ) : ℝ) = (Nat.find h2 : ℝ) - 1 := by rw [Nat.cast_sub h3]; norm_num
        rw [not_le] at h4
        have h6 : M + ((Nat.find h2 - 1 : ℕ) : ℝ) + 1 < O u := h4
        rw [h5] at h6; linarith
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [indicator_of_mem (show u ∈ {u | M + n < O u} from hn1)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hO.nn u) hn2 4)) _
  refine (setLIntegral_mono' (hms M) h1).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  have hmn : ∀ n : ℕ, Measurable ({u | M + (n : ℝ) < O u}.indicator (fun u => ENNReal.ofReal ((M + n + 1) ^ 4) * m.WW₀ v u)) := fun n => (hW.const_mul _).indicator (hms _)
  rw [lintegral_tsum fun n => (hmn n).aemeasurable]
  have h2 : ∀ n : ℕ, ∫⁻ u, {u | M + (n : ℝ) < O u}.indicator (fun u => ENNReal.ofReal ((M + n + 1) ^ 4) * m.WW₀ v u) u ∂m.P ≤ ENNReal.ofReal (Cg6 ha * K * Real.exp (-(a * M ^ 2 / 2)) * Zc v * (1 / ((n : ℝ) + 1) ^ 2)) := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [lintegral_indicator (hms _), lintegral_const_mul _ hW, pA_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := h (M + n) (by positivity)
    have h4 := hpg (M + n) (by positivity)
    set x := M + (n : ℝ) with hx
    have hx0 : 0 ≤ x := by positivity
    have e1 : Real.exp (-(a * x ^ 2)) = Real.exp (-(a * x ^ 2 / 2)) * Real.exp (-(a * x ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (-(a * x ^ 2 / 2)) ≤ Real.exp (-(a * M ^ 2 / 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : M ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hM (by linarith) 2
      have := mul_le_mul_of_nonneg_left this ha.le
      linarith
    have h6 : (x + 1) ^ 4 * Real.exp (-(a * x ^ 2 / 2)) ≤ Cg6 ha * (1 / ((n : ℝ) + 1) ^ 2) := by
      have h7 : ((n : ℝ) + 1) ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      calc (x + 1) ^ 4 * Real.exp (-(a * x ^ 2 / 2)) * ((n : ℝ) + 1) ^ 2 ≤ (x + 1) ^ 4 * Real.exp (-(a * x ^ 2 / 2)) * (x + 1) ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = (x + 1) ^ 6 * Real.exp (-(a * x ^ 2 / 2)) := by ring
        _ ≤ _ := h4
    calc (x + 1) ^ 4 * (pA v {u | x < O u} * Zc v) ≤ (x + 1) ^ 4 * (K * Real.exp (-(a * x ^ 2)) * Zc v) := by gcongr
      _ = K * Zc v * (((x + 1) ^ 4 * Real.exp (-(a * x ^ 2 / 2))) * Real.exp (-(a * x ^ 2 / 2))) := by rw [e1]; ring
      _ ≤ K * Zc v * ((Cg6 ha * (1 / ((n : ℝ) + 1) ^ 2)) * Real.exp (-(a * M ^ 2 / 2))) := by gcongr
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  have hsN : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
    have h3 : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) + 1) := fun N => by
      induction N with
      | zero => norm_num
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h4 : 1 / (((N + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    intro N
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N)) fun i _ _ => by positivity).trans ((h3 N).trans ?_)
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := summable_of_sum_range_le (fun n => by positivity) hsN
  have hs2 : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := hs.tsum_le_of_sum_range_le hsN
  have hK' : 0 ≤ Cg6 ha * K * Real.exp (-(a * M ^ 2 / 2)) * Zc v := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ Cg6 ha * K * Real.exp (-(a * M ^ 2 / 2)) * Zc v * 2 := mul_le_mul_of_nonneg_left hs2 hK'
    _ = _ := by ring

/-- 四次矩的尾：`T` 与 `M` 之间用概率，`M` 以上用 Gauss 尾。 -/
theorem four_t (hO : Ob O) {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (h : ∀ T, 0 ≤ T → pA v {u | T < O u} ≤ K * Real.exp (-(a * T ^ 2))) {M : ℝ} (hM : 0 ≤ M) (T : ℝ) :
    ∫⁻ u in {u | T < O u}, ENNReal.ofReal (O u ^ 4) * m.WW₀ v u ∂m.P ≤ ENNReal.ofReal ((M ^ 4 * pA v {u | T < O u} + 2 * Cg6 ha * K * Real.exp (-(a * M ^ 2 / 2))) * Zc v) := by
  have hC : 0 < Cg6 ha := (poly_g ha).choose_spec.1
  have hZ := Zc_pos v
  have hms : ∀ T, MeasurableSet {u | T < O u} := fun T => measurableSet_lt measurable_const hO.meas
  have hW := (m.WW₀_gw v).meas
  have h1 : ∀ u, {u | T < O u}.indicator (fun u => ENNReal.ofReal (O u ^ 4) * m.WW₀ v u) u ≤ {u | T < O u}.indicator (fun u => ENNReal.ofReal (M ^ 4) * m.WW₀ v u) u + {u | M < O u}.indicator (fun u => ENNReal.ofReal (O u ^ 4) * m.WW₀ v u) u := fun u => by
    by_cases h1 : T < O u
    · rw [indicator_of_mem (show u ∈ {u | T < O u} from h1), indicator_of_mem (show u ∈ {u | T < O u} from h1)]
      by_cases h2 : M < O u
      · rw [indicator_of_mem (show u ∈ {u | M < O u} from h2)]; exact le_add_self
      · refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hO.nn u) (not_lt.1 h2) 4)) _) le_self_add
    · rw [indicator_of_notMem (show u ∉ {u | T < O u} from h1)]; exact bot_le
  rw [← lintegral_indicator (hms T)]
  have m1 : Measurable ({u | T < O u}.indicator (fun u => ENNReal.ofReal (M ^ 4) * m.WW₀ v u)) := (hW.const_mul _).indicator (hms _)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left m1, lintegral_indicator (hms T), lintegral_indicator (hms M), lintegral_const_mul _ hW, pA_eq, add_mul,
    ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity) (pA_nonneg v _)) hZ.le) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact add_le_add le_rfl (four_g hO ha hK h hM)

end

end Md

end FC

end Flow

end ConformalPhi4
