import ConformalQFT.ProcessNets
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Gaussian moments and the first Borel-Cantelli lemma on successive finite nets. -/

open ConformalPhi4 MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace ConformalQFT.Process
noncomputable section

private def moment (m : ℕ) : ℝ := ∫ x, ‖x‖ ^ (2*m) ∂gaussianReal 0 1

private lemma moment_nonneg (m : ℕ) : 0 ≤ moment m :=
  integral_nonneg fun _ => by positivity

/-- Scaling by the standard deviation also works for a point mass at zero. -/
private lemma moment_scale (v : ℝ≥0) (m : ℕ) :
    ∫ x, ‖x‖ ^ (2*m) ∂gaussianReal 0 v = (v : ℝ) ^ m * moment m := by
  have he : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  rw [← he, integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    pow_mul (Real.sqrt _), Real.sq_sqrt v.coe_nonneg, integral_const_mul, moment]

private lemma gaussian_tail (v : ℝ≥0) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 v).real {x | a < ‖x‖} ≤ ((v : ℝ) / a ^ 2) ^ m * moment m := by
  have hi : Integrable (fun x : ℝ => ‖x‖ ^ (2*m)) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' _ (by finiteness)).integrable_norm_pow'
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => by
    change 0 ≤ ‖x‖ ^ (2*m)
    positivity) hi (a ^ (2*m))
  rw [moment_scale] at h
  refine (measureReal_mono (μ := gaussianReal 0 v)
    (show {x : ℝ | a < ‖x‖} ⊆ {x : ℝ | a ^ (2*m) ≤ ‖x‖ ^ (2*m)} from
      fun _ hx => pow_le_pow_left₀ ha.le (le_of_lt hx) _)).trans ?_
  rw [div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

variable {μ : Measure (R3 → ℝ)}

private lemma increment_tail {D q r : ℝ} (hr : 0 < r) (n m : ℕ) (x y : R3)
    {v : ℝ≥0} (hv : (v : ℝ) ≤ D * q ^ n)
    (h : μ.map (fun f => f x - f y) = gaussianReal 0 v) :
    μ.real {f | r ^ n < dist (f x) (f y)} ≤
      D ^ m * moment m * ((q / r ^ 2) ^ m) ^ n := by
  have hm : Measurable (fun f : R3 → ℝ => f x - f y) := by fun_prop
  have hs : MeasurableSet {u : ℝ | r ^ n < ‖u‖} := measurableSet_lt measurable_const measurable_norm
  simp only [dist_eq_norm]
  change μ.real ((fun f => f x - f y) ⁻¹' {u : ℝ | r ^ n < ‖u‖}) ≤ _
  rw [← map_measureReal_apply hm hs, h]
  refine (gaussian_tail v m (pow_pos hr n)).trans ?_
  calc
    _ ≤ (D * q ^ n / (r ^ n) ^ 2) ^ m * moment m :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hv (by positivity)) _)
        (moment_nonneg m)
    _ = _ := by
      rw [pow_right_comm r n 2, mul_div_assoc, ← div_pow, mul_pow, pow_right_comm _ n m]
      ring

private lemma grid_card {s : ℕ → Finset R3} {N : ℕ} (hN : 1 ≤ N)
    (hs : ∀ n, (s n).card ≤ N ^ n) (z : R3) (n : ℕ) :
    ((grid s z n).card : ℝ) ≤ (N + 2 : ℝ) * (N : ℝ) ^ n := by
  classical
  suffices h : (grid s z n).card ≤ (N + 2) * N ^ n by exact_mod_cast h
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hs n) (hs (n+1)))) 1).trans ?_
  rw [pow_succ]
  nlinarith [one_le_pow₀ hN (n := n)]

variable [IsProbabilityMeasure μ]

/-- A power of the Gaussian variance decay beats the number of net pairs. -/
private lemma control_of_decay {s : ℕ → Finset R3} {N : ℕ} (hN : 1 ≤ N)
    (hs : ∀ n, (s n).card ≤ N ^ n) {D q : ℝ} (hD : 0 < D) (hq : 0 < q) (hq' : q < 1)
    (hinc : ∀ (n : ℕ) (x y : R3), dist x y ≤ 3 * (1/2 : ℝ) ^ n →
      ∃ v : ℝ≥0, (v : ℝ) ≤ D * q ^ n ∧ μ.map (fun f => f x - f y) = gaussianReal 0 v) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z, ∀ᵐ f ∂μ, Controlled s z r f := by
  classical
  have hq₁ : Real.sqrt q < 1 := by
    simpa using (Real.sqrt_lt_sqrt_iff hq.le).mpr hq'
  obtain ⟨r, hqr, hr'⟩ := exists_between hq₁
  have hr := (Real.sqrt_nonneg q).trans_lt hqr
  let b := q / r ^ 2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by
    rw [show b = q / r ^ 2 from rfl, div_lt_one (by positivity)]
    nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
  have ht : Tendsto (fun m : ℕ => (N : ℝ) ^ 2 * b ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul ((N : ℝ) ^ 2)
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨r, hr, hr', fun z => ?_⟩
  let pairs := fun n => (grid s z n ×ˢ grid s z n).filter
    (fun xy => dist xy.1 xy.2 ≤ 3 * (1/2 : ℝ) ^ n)
  let event := fun (n : ℕ) (xy : R3 × R3) => {f : R3 → ℝ | r ^ n < dist (f xy.1) (f xy.2)}
  let bad := fun n => ⋃ xy ∈ pairs n, event n xy
  let A := D ^ m * moment m
  have hA : 0 ≤ A := mul_nonneg (by positivity) (moment_nonneg _)
  have hbad (n : ℕ) : μ.real (bad n) ≤ ((N + 2 : ℝ) ^ 2 * A) * ((N : ℝ)^2 * b^m)^n := by
    have hc : ((pairs n).card : ℝ) ≤ ((N + 2 : ℝ) * (N : ℝ) ^ n) ^ 2 := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
      rw [Finset.card_product, Nat.cast_mul, ← sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (grid_card hN hs z n) _
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _xy ∈ pairs n, A * (b ^ m) ^ n := by
        refine Finset.sum_le_sum fun xy hxy => ?_
        obtain ⟨v, hv, he⟩ := hinc n xy.1 xy.2 (Finset.mem_filter.mp hxy).2
        exact increment_tail hr n m _ _ hv he
      _ = (pairs n).card * (A * (b ^ m) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 2 : ℝ) * (N : ℝ) ^ n) ^ 2 * (A * (b ^ m) ^ n) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [mul_pow, pow_right_comm (N : ℝ) n 2, mul_pow]; ring
  have hsum := (summable_geometric_of_lt_one (by positivity) hm).mul_left
    ((N + 2 : ℝ) ^ 2 * A)
  have hfin : ∑' n, μ (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum fun n => ?_)
    simpa using ENNReal.ofReal_le_ofReal (hbad n)
  filter_upwards [ae_eventually_notMem hfin] with f hf
  filter_upwards [hf] with n hn
  intro x hx y hy hd
  exact le_of_not_gt fun he => hn (mem_iUnion₂.mpr
    ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hd⟩, he⟩)

lemma continuous_modification {K : R3 → ℝ}
    (hinc : ∀ x y, μ.map (fun φ => φ x - φ y) = gaussianReal 0 (2 * (K 0 - K (x - y))).toNNReal)
    {C α : ℝ} (hc : 0 < C) (ha : 0 < α) (hb : ∀ x, K 0 - K x ≤ C * ‖x‖ ^ α) :
    ∃ F : (R3 → ℝ) → ContinuousMap R3 ℝ, ∀ x, ∀ᵐ f ∂μ, F f x = f x := by
  obtain ⟨N, s, p, hN, hs, hp⟩ := exists_nets
  let q := (1/2 : ℝ) ^ α
  let D := 2 * C * (3 : ℝ) ^ α
  have hq : 0 < q := by unfold q; positivity
  have hD : 0 < D := by unfold D; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have h (n : ℕ) (x y : R3) (hxy : dist x y ≤ 3 * (1/2 : ℝ) ^ n) :
      ∃ v : ℝ≥0, (v : ℝ) ≤ D * q ^ n ∧ μ.map (fun f => f x - f y) = gaussianReal 0 v := by
    refine ⟨_, ?_, hinc x y⟩
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    rw [dist_eq_norm] at hxy
    calc
      _ ≤ 2 * (C * ‖x-y‖ ^ α) := by gcongr; exact hb _
      _ ≤ 2 * (C * (3 * (1/2 : ℝ) ^ n) ^ α) := by gcongr
      _ = D * q ^ n := by
        unfold D q
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_pow_comm (by norm_num)]
        ring
  obtain ⟨r, hr, hr', hf⟩ := control_of_decay hN hs hD hq hq' h
  exact exists_continuous_version hp hr hr' hf

end
end ConformalQFT.Process
