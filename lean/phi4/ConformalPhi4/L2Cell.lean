/-
高斯胞腔，平移的方向是平方可和的序列（`stdCell` 只允许有限支的序列）。

`⟨g, ξ⟩ = Σ_n g_n ξ_n` 沿一个子列几乎处处收敛；Cameron–Martin 公式由有限支的情形取极限。
-/
import ConformalPhi4.ProdCell

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

/-- 平方可和的序列。 -/
structure LS where
  c : ℕ → ℝ
  sum : Summable fun n => c n ^ 2

namespace LS

variable (g : LS)

/-- `|g|²`。 -/
noncomputable def S : ℝ := ∑' n, g.c n ^ 2

noncomputable instance : Norm LS := ⟨fun g => √g.S⟩

lemma S_nonneg : 0 ≤ g.S := tsum_nonneg fun _ => sq_nonneg _

lemma norm_sq : ‖g‖ ^ 2 = g.S := Real.sq_sqrt g.S_nonneg

/-- 部分和 `Σ_{i<n} g_i²`。 -/
noncomputable def s (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, g.c i ^ 2

lemma s_le (n : ℕ) : g.s n ≤ g.S := g.sum.sum_le_tsum _ fun _ _ => sq_nonneg _
lemma s_nonneg (n : ℕ) : 0 ≤ g.s n := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma s_mono : Monotone g.s := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun _ _ _ => sq_nonneg _
lemma s_lim : Tendsto g.s atTop (𝓝 g.S) := g.sum.hasSum.tendsto_sum_nat

lemma s0 : g.s 0 = 0 := by simp [s]

/-- `[m, n)` 上的一段。 -/
noncomputable def ic (m n : ℕ) : FS ℕ := ⟨fun i => if i ∈ Finset.Ico m n then g.c i else 0, Finset.Ico m n, fun _ h => if_neg h⟩

lemma ic_norm (m n : ℕ) : ‖g.ic m n‖ ^ 2 = ∑ i ∈ Finset.Ico m n, g.c i ^ 2 := by
  rw [FS.norm_sq]; exact Finset.sum_congr rfl fun i hi => by simp only [ic] at *; rw [if_pos hi]

lemma ic_norm' {m n : ℕ} (h : m ≤ n) : ‖g.ic m n‖ ^ 2 = g.s n - g.s m := by
  rw [ic_norm, s, s, Finset.sum_Ico_eq_sub _ h]

/-- 部分和 `Σ_{i<n} g_i ξ_i`。 -/
noncomputable def p (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, g.c i * x i

lemma p_eq (n : ℕ) (x : ℕ → ℝ) : (g.ic 0 n).lin x = g.p n x := by
  rw [FS.lin, p, Finset.range_eq_Ico]; exact Finset.sum_congr rfl fun i hi => by simp only [ic] at *; rw [if_pos hi]

lemma p_sub {m n : ℕ} (h : m ≤ n) (x : ℕ → ℝ) : (g.ic m n).lin x = g.p n x - g.p m x := by
  rw [p, p, ← Finset.sum_Ico_eq_sub _ h, FS.lin]; exact Finset.sum_congr rfl fun i hi => by simp only [ic] at *; rw [if_pos hi]

lemma p_meas (n : ℕ) : Measurable (g.p n) := by unfold p; fun_prop

lemma p_exp (n : ℕ) (t : ℝ) : Integrable (fun x => Real.exp (t * g.p n x)) (stdγ ℕ) ∧ ∫ x, Real.exp (t * g.p n x) ∂(stdγ ℕ) = Real.exp (t ^ 2 * g.s n / 2) := by
  have h := gau_std (g.ic 0 n) t
  rw [g.ic_norm' (Nat.zero_le n)] at h
  simp only [p_eq] at h
  have h0 : g.s 0 = 0 := by simp [s]
  rwa [h0, sub_zero] at h

/-- `E|⟨g, ξ⟩| ≤ 4 δ`，`|g| ≤ δ`，`δ > 0`。 -/
lemma _root_.ConformalPhi4.Reveal.FS.abs_le (g : FS ℕ) {δ : ℝ} (hδ : 0 < δ) (h : ‖g‖ ^ 2 ≤ δ ^ 2) : ∫⁻ x, ‖g.lin x‖ₑ ∂(stdγ ℕ) ≤ ENNReal.ofReal (4 * δ) := by
  have hm := g.lin_meas
  have hE : ∀ t, ∫⁻ x, ENNReal.ofReal (Real.exp (t * g.lin x)) ∂(stdγ ℕ) = ENNReal.ofReal (Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2)) := fun t => by
    obtain ⟨h1, h2⟩ := gau_std g t
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have h1 : ∀ x, ‖g.lin x‖ₑ ≤ ENNReal.ofReal δ * (ENNReal.ofReal (Real.exp (δ⁻¹ * g.lin x)) + ENNReal.ofReal (Real.exp (-δ⁻¹ * g.lin x))) := fun x => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul hδ.le, Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : |δ⁻¹ * g.lin x| ≤ Real.exp (δ⁻¹ * g.lin x) + Real.exp (-δ⁻¹ * g.lin x) := by
      rcases abs_cases (δ⁻¹ * g.lin x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3]
      · linarith [Real.add_one_le_exp (δ⁻¹ * g.lin x), Real.exp_pos (-δ⁻¹ * g.lin x)]
      · have := Real.add_one_le_exp (-(δ⁻¹ * g.lin x))
        rw [neg_mul]; linarith [Real.exp_pos (δ⁻¹ * g.lin x)]
    rw [abs_mul, abs_of_pos (inv_pos.2 hδ)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at h3
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), hE, hE, neg_sq, ← two_mul]
  have h2 : Real.exp (δ⁻¹ ^ 2 * ‖g‖ ^ 2 / 2) ≤ 2 := by
    have h3 : δ⁻¹ ^ 2 * ‖g‖ ^ 2 ≤ 1 := by
      calc _ ≤ δ⁻¹ ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
        _ = 1 := by field_simp
    have h4 : Real.exp (δ⁻¹ ^ 2 * ‖g‖ ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    refine h4.trans ?_
    have h5 := Real.add_one_le_exp (-(1 / 2) : ℝ)
    have h6 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc ENNReal.ofReal δ * (2 * ENNReal.ofReal (Real.exp (δ⁻¹ ^ 2 * ‖g‖ ^ 2 / 2))) ≤ ENNReal.ofReal δ * (2 * ENNReal.ofReal 2) := by gcongr
    _ = ENNReal.ofReal (4 * δ) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hδ.le]
        congr 1; ring

/-- 子列。 -/
lemma ex_sub : ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ j, g.S - g.s (N j) ≤ ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
  refine extraction_forall_of_eventually (P := fun j n => g.S - g.s n ≤ ((2 : ℝ)⁻¹ ^ j) ^ 2) fun j => ?_
  have h1 : Tendsto (fun n => g.S - g.s n) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := g.S)).sub g.s_lim
    rwa [sub_self] at this
  exact (h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ j) ^ 2))).mono fun n h => h.le

noncomputable def N : ℕ → ℕ := g.ex_sub.choose
lemma N_mono : StrictMono g.N := g.ex_sub.choose_spec.1
lemma N_spec (j : ℕ) : g.S - g.s (g.N j) ≤ ((2 : ℝ)⁻¹ ^ j) ^ 2 := g.ex_sub.choose_spec.2 j

/-- 增量。 -/
noncomputable def dl (j : ℕ) (x : ℕ → ℝ) : ℝ := g.p (g.N (j + 1)) x - g.p (g.N j) x

lemma dl_meas (j : ℕ) : Measurable (g.dl j) := (g.p_meas _).sub (g.p_meas _)

/-- 收敛的集合。 -/
def Con : Set (ℕ → ℝ) := {x | ∑' j, ‖g.dl j x‖ₑ ≠ ⊤}

lemma Con_meas : MeasurableSet g.Con := by
  have h : Measurable fun x => ∑' j, ‖g.dl j x‖ₑ := Measurable.tsum fun j => (g.dl_meas j).enorm
  exact h (measurableSet_singleton ⊤).compl

lemma ae_Con : ∀ᵐ x ∂(stdγ ℕ), x ∈ g.Con := by
  have h1 : ∫⁻ x, ∑' j, ‖g.dl j x‖ₑ ∂(stdγ ℕ) ≠ ⊤ := by
    rw [lintegral_tsum fun j => (g.dl_meas j).enorm.aemeasurable]
    have h2 : ∀ j, ∫⁻ x, ‖g.dl j x‖ₑ ∂(stdγ ℕ) ≤ 4 * (2 : ℝ≥0∞)⁻¹ ^ j := fun j => by
      have hj := (g.N_mono (Nat.lt_succ_self j)).le
      have h3 := (g.ic (g.N j) (g.N (j + 1))).abs_le (δ := (2 : ℝ)⁻¹ ^ j) (by positivity) (by
        rw [g.ic_norm' hj]; linarith [g.N_spec j, g.s_le (g.N (j + 1))])
      simp only [g.p_sub hj] at h3
      refine h3.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by norm_num) (by norm_num)
  exact (ae_lt_top (Measurable.tsum fun j => (g.dl_meas j).enorm) h1).mono fun x h => h.ne

open Classical in
/-- **`⟨g, ξ⟩`。** -/
noncomputable def lin (x : ℕ → ℝ) : ℝ := if x ∈ g.Con then g.p (g.N 0) x + ∑' j, g.dl j x else 0

lemma dl_sum {x : ℕ → ℝ} (h : x ∈ g.Con) : Summable fun j => g.dl j x := by
  have h1 : Summable fun j => ‖g.dl j x‖ := by
    refine (ENNReal.summable_toReal h).congr fun j => ?_
    rw [toReal_enorm]
  exact h1.of_norm

lemma lin_lim {x : ℕ → ℝ} (h : x ∈ g.Con) : Tendsto (fun j => g.p (g.N j) x) atTop (𝓝 (g.lin x)) := by
  rw [lin, if_pos h]
  have h1 := (g.dl_sum h).hasSum.tendsto_sum_nat.const_add (g.p (g.N 0) x)
  refine h1.congr fun j => ?_
  have h2 : ∑ i ∈ Finset.range j, g.dl i x = g.p (g.N j) x - g.p (g.N 0) x := Finset.sum_range_sub (fun k => g.p (g.N k) x) j
  rw [h2]; ring

lemma lin_meas : Measurable g.lin := by
  classical
  refine measurable_of_tendsto_metrizable (f := fun j x => if x ∈ g.Con then g.p (g.N j) x else 0)
    (fun j => Measurable.ite g.Con_meas (g.p_meas _) measurable_const) (tendsto_pi_nhds.2 fun x => ?_)
  by_cases h : x ∈ g.Con
  · simp only [if_pos h]; exact g.lin_lim h
  · simp only [if_neg h]; rw [lin, if_neg h]; exact tendsto_const_nhds

lemma p_shift (n : ℕ) (x : ℕ → ℝ) : g.p n (x + g.c) = g.p n x + g.s n := by
  rw [p, p, s, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

lemma Con_shift {x : ℕ → ℝ} (h : x ∈ g.Con) : x + g.c ∈ g.Con := by
  have h1 : ∀ j, ‖g.dl j (x + g.c)‖ₑ ≤ ‖g.dl j x‖ₑ + ENNReal.ofReal (g.s (g.N (j + 1)) - g.s (g.N j)) := fun j => by
    have h0 : 0 ≤ g.s (g.N (j + 1)) - g.s (g.N j) := sub_nonneg.2 (g.s_mono (g.N_mono (Nat.lt_succ_self j)).le)
    have e : g.dl j (x + g.c) = g.dl j x + (g.s (g.N (j + 1)) - g.s (g.N j)) := by simp only [dl, p_shift]; ring
    rw [e]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg h0]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.2 ⟨h, ?_⟩
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal g.S) ENNReal.ofReal_ne_top ?_
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.2 (g.s_mono (g.N_mono (Nat.lt_succ_self j)).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_range_sub (fun j => g.s (g.N j))]
  linarith [g.s_le (g.N n), g.s_nonneg (g.N 0)]

lemma lin_add {x : ℕ → ℝ} (h : x ∈ g.Con) : g.lin (x + g.c) = g.lin x + ‖g‖ ^ 2 := by
  refine tendsto_nhds_unique (g.lin_lim (g.Con_shift h)) ?_
  simp only [p_shift, norm_sq]
  exact (g.lin_lim h).add (g.s_lim.comp g.N_mono.tendsto_atTop)

/-! ### 指数的收敛 -/

/-- `L²` 距离。 -/
lemma exp_L2 (t : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    ∫⁻ x, ENNReal.ofReal ((Real.exp (t * g.p (g.N k) x) - Real.exp (t * g.p (g.N j) x)) ^ 2) ∂(stdγ ℕ) ≤
      ENNReal.ofReal (2 * (Real.exp (2 * t ^ 2 * g.S) - Real.exp (2 * t ^ 2 * g.s (g.N j)))) := by
  obtain ⟨a1, a2⟩ := g.p_exp (g.N k) (2 * t)
  obtain ⟨b1, b2⟩ := g.p_exp (g.N j) (2 * t)
  -- 交叉项
  have hN := g.N_mono.monotone hjk
  set q : FS ℕ := ⟨fun i => if i < g.N j then 2 * g.c i else if i < g.N k then g.c i else 0, Finset.range (g.N k), fun i hi => by
    rw [Finset.mem_range, not_lt] at hi
    rw [if_neg (by omega), if_neg (by omega)]⟩ with hq
  have hql : ∀ x, q.lin x = g.p (g.N k) x + g.p (g.N j) x := fun x => by
    have e : g.p (g.N j) x = ∑ i ∈ Finset.range (g.N k), if i < g.N j then g.c i * x i else 0 := by
      rw [← Finset.sum_filter, p]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [e, p, ← Finset.sum_add_distrib, FS.lin]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [hq]
    split_ifs <;> ring
  have hqn : ‖q‖ ^ 2 = g.s (g.N k) + 3 * g.s (g.N j) := by
    have e : g.s (g.N j) = ∑ i ∈ Finset.range (g.N k), if i < g.N j then g.c i ^ 2 else 0 := by
      rw [← Finset.sum_filter, s]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [FS.norm_sq, e, s, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [hq]
    split_ifs <;> ring
  obtain ⟨c1, c2⟩ := gau_std q t
  rw [hqn] at c2
  simp only [hql] at c1 c2
  have e1 : ∀ x, (Real.exp (t * g.p (g.N k) x) - Real.exp (t * g.p (g.N j) x)) ^ 2 =
      Real.exp (2 * t * g.p (g.N k) x) + Real.exp (2 * t * g.p (g.N j) x) - 2 * Real.exp (t * (g.p (g.N k) x + g.p (g.N j) x)) := fun x => by
    rw [sub_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc 2 (Real.exp _), ← Real.exp_add]
    push_cast
    rw [show 2 * (t * g.p (g.N k) x) = 2 * t * g.p (g.N k) x by ring, show 2 * (t * g.p (g.N j) x) = 2 * t * g.p (g.N j) x by ring,
      show t * g.p (g.N k) x + t * g.p (g.N j) x = t * (g.p (g.N k) x + g.p (g.N j) x) by ring]
    ring
  simp only [e1]
  have hI : Integrable (fun x => Real.exp (2 * t * g.p (g.N k) x) + Real.exp (2 * t * g.p (g.N j) x) - 2 * Real.exp (t * (g.p (g.N k) x + g.p (g.N j) x))) (stdγ ℕ) :=
    (a1.add b1).sub (c1.const_mul 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => by
    show 0 ≤ Real.exp (2 * t * g.p (g.N k) x) + Real.exp (2 * t * g.p (g.N j) x) - 2 * Real.exp (t * (g.p (g.N k) x + g.p (g.N j) x))
    rw [← e1]; exact sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hi : ∫ x, (Real.exp (2 * t * g.p (g.N k) x) + Real.exp (2 * t * g.p (g.N j) x) - 2 * Real.exp (t * (g.p (g.N k) x + g.p (g.N j) x))) ∂(stdγ ℕ) =
      Real.exp ((2 * t) ^ 2 * g.s (g.N k) / 2) + Real.exp ((2 * t) ^ 2 * g.s (g.N j) / 2) - 2 * Real.exp (t ^ 2 * (g.s (g.N k) + 3 * g.s (g.N j)) / 2) := by
    refine (integral_sub (a1.add b1) (c1.const_mul 2)).trans ?_
    rw [integral_const_mul, c2]
    congr 1
    refine (integral_add a1 b1).trans ?_
    rw [a2, b2]
  rw [hi]
  have h1 : Real.exp ((2 * t) ^ 2 * g.s (g.N k) / 2) ≤ Real.exp (2 * t ^ 2 * g.S) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (g.s_le (g.N k)) (sq_nonneg t)])
  have h2 : Real.exp ((2 * t) ^ 2 * g.s (g.N j) / 2) = Real.exp (2 * t ^ 2 * g.s (g.N j)) := by congr 1; ring
  have h3 : Real.exp (2 * t ^ 2 * g.s (g.N j)) ≤ Real.exp (t ^ 2 * (g.s (g.N k) + 3 * g.s (g.N j)) / 2) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (g.s_mono hN) (sq_nonneg t)])
  have h4 : Real.exp (2 * t ^ 2 * g.s (g.N j)) ≤ Real.exp (2 * t ^ 2 * g.S) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (g.s_le (g.N j)) (sq_nonneg t)])
  rw [h2]; linarith

/-- `e^{t p_j} → e^{t ⟨g, ξ⟩}` 于 `L¹`。 -/
lemma exp_L1 (t : ℝ) : Tendsto (fun j => ∫⁻ x, ‖Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x)‖ₑ ∂(stdγ ℕ)) atTop (𝓝 0) := by
  set D : ℕ → ℝ := fun j => 2 * (Real.exp (2 * t ^ 2 * g.S) - Real.exp (2 * t ^ 2 * g.s (g.N j))) with hD
  have hD0 : Tendsto D atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => Real.exp (2 * t ^ 2 * g.s (g.N j))) atTop (𝓝 (Real.exp (2 * t ^ 2 * g.S))) :=
      (Real.continuous_exp.tendsto _).comp ((g.s_lim.comp g.N_mono.tendsto_atTop).const_mul _)
    have := (tendsto_const_nhds (x := Real.exp (2 * t ^ 2 * g.S))).sub h1
    simpa using this.const_mul 2
  -- Fatou
  have hL2 : ∀ j, ∫⁻ x, ENNReal.ofReal ((Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x)) ^ 2) ∂(stdγ ℕ) ≤ ENNReal.ofReal (D j) := fun j => by
    have h1 : ∀ᵐ x ∂(stdγ ℕ), ENNReal.ofReal ((Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x)) ^ 2) =
        liminf (fun k => ENNReal.ofReal ((Real.exp (t * g.p (g.N k) x) - Real.exp (t * g.p (g.N j) x)) ^ 2)) atTop := by
      filter_upwards [g.ae_Con] with x hx
      refine (Tendsto.liminf_eq ?_).symm
      have hc : Continuous fun u : ℝ => ENNReal.ofReal ((Real.exp (t * u) - Real.exp (t * g.p (g.N j) x)) ^ 2) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (hc.tendsto _).comp (g.lin_lim hx)
    have hm : ∀ k, Measurable fun x => ENNReal.ofReal ((Real.exp (t * g.p (g.N k) x) - Real.exp (t * g.p (g.N j) x)) ^ 2) := fun k => by
      have := g.p_meas (g.N k); have := g.p_meas (g.N j); fun_prop
    rw [lintegral_congr_ae h1]
    refine (lintegral_liminf_le hm).trans ?_
    refine (liminf_le_liminf (v := fun _ => ENNReal.ofReal (D j)) ((eventually_ge_atTop j).mono fun k hk => g.exp_L2 t hk)).trans (by rw [liminf_const])
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun _ _ => le_top⟩
  set δ : ℝ := ε.toReal / 2 with hδ
  have hδ0 : 0 < δ := half_pos (ENNReal.toReal_pos hε.ne' hεt)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hD0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2)))
  refine ⟨j₀, fun j hj => ?_⟩
  have hml := g.lin_meas
  have hmp := g.p_meas (g.N j)
  have h1 : ∀ x, ‖Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x)‖ₑ ≤ ENNReal.ofReal δ +
      ENNReal.ofReal δ⁻¹ * ENNReal.ofReal ((Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x)) ^ 2) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hδ0.le (by positivity), Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    set u := Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x) with hu
    have h2 : δ * |u| ≤ δ ^ 2 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (δ - |u|), abs_nonneg u]
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hδ0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop)]
  calc _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (δ ^ 2) := by
        gcongr; exact (hL2 j).trans (ENNReal.ofReal_le_ofReal (hj₀ j hj).le)
    _ = ENNReal.ofReal ε.toReal := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hδ0.le (by positivity)]
        congr 1; rw [hδ]; field_simp; ring
    _ = ε := ENNReal.ofReal_toReal hεt

/-- 指数矩。 -/
theorem gau (t : ℝ) : Integrable (fun x => Real.exp (t * g.lin x)) (stdγ ℕ) ∧ ∫ x, Real.exp (t * g.lin x) ∂(stdγ ℕ) = Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2) := by
  have hml := g.lin_meas
  have hm : ∀ j, Measurable fun x => Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x) := fun j => by
    have := g.p_meas (g.N j); fun_prop
  have h1 := g.exp_L1 t
  obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hd : Integrable (fun x => Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x)) (stdγ ℕ) := ⟨(hm j).aestronglyMeasurable, hj⟩
  have hI : Integrable (fun x => Real.exp (t * g.lin x)) (stdγ ℕ) := by
    refine (hd.add (g.p_exp (g.N j) t).1).congr (ae_of_all _ fun x => ?_)
    show Real.exp (t * g.lin x) - Real.exp (t * g.p (g.N j) x) + Real.exp (t * g.p (g.N j) x) = _
    ring
  refine ⟨hI, ?_⟩
  have h2 : Tendsto (fun j => ∫ x, Real.exp (t * g.p (g.N j) x) ∂(stdγ ℕ)) atTop (𝓝 (∫ x, Real.exp (t * g.lin x) ∂(stdγ ℕ))) := by
    refine tendsto_integral_of_L1 _ hI.aestronglyMeasurable (Eventually.of_forall fun j => (g.p_exp (g.N j) t).1) ?_
    refine h1.congr fun j => lintegral_congr fun x => ?_
    rw [← enorm_neg]; congr 1; ring
  refine tendsto_nhds_unique h2 ?_
  simp only [(g.p_exp _ t).2, norm_sq]
  exact (Real.continuous_exp.tendsto _).comp (((g.s_lim.comp g.N_mono.tendsto_atTop).const_mul (t ^ 2)).div_const 2)

/-- 均值为零。 -/
theorem mean : Integrable g.lin (stdγ ℕ) ∧ ∫ x, g.lin x ∂(stdγ ℕ) = 0 := by
  have hml := g.lin_meas
  have hI : Integrable g.lin (stdγ ℕ) := by
    refine ((g.gau 1).1.add (g.gau (-1)).1).mono' hml.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    show |g.lin x| ≤ Real.exp (1 * g.lin x) + Real.exp (-1 * g.lin x)
    rcases abs_cases (g.lin x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3]
    · linarith [Real.add_one_le_exp (1 * g.lin x), Real.exp_pos (-1 * g.lin x)]
    · linarith [Real.add_one_le_exp (-1 * g.lin x), Real.exp_pos (1 * g.lin x)]
  refine ⟨hI, ?_⟩
  -- `t ↦ E e^{t X} ≥ 1 + t E X`
  set m := ∫ x, g.lin x ∂(stdγ ℕ) with hm
  have h1 : ∀ t : ℝ, 1 + t * m ≤ Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2) := fun t => by
    rw [← (g.gau t).2, hm]
    have h2 : ∫ x, (1 + t * g.lin x) ∂(stdγ ℕ) = 1 + t * ∫ x, g.lin x ∂(stdγ ℕ) := by
      rw [integral_add (integrable_const 1) (hI.const_mul t), integral_const_mul]; simp
    rw [← h2]
    exact integral_mono ((integrable_const 1).add (hI.const_mul t)) (g.gau t).1 fun x => by
      have := Real.add_one_le_exp (t * g.lin x); show 1 + t * g.lin x ≤ _; linarith
  by_contra hne
  -- 取小的 `t = s m`
  have h3 : ∀ s : ℝ, 0 < s → s ≤ 1 → s * m ^ 2 ≤ s ^ 2 * (m ^ 2 * ‖g‖ ^ 2 / 2) * Real.exp (m ^ 2 * ‖g‖ ^ 2 / 2) := fun s hs hs1 => by
    have h4 := h1 (s * m)
    set u := (s * m) ^ 2 * ‖g‖ ^ 2 / 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h5 : Real.exp u ≤ 1 + u * Real.exp u := by
      have := Real.add_one_le_exp (-u)
      have h6 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos u]
    have h6 : Real.exp u ≤ Real.exp (m ^ 2 * ‖g‖ ^ 2 / 2) := Real.exp_le_exp.2 (by
      rw [hu, mul_pow]
      have : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
      have : 0 ≤ m ^ 2 * ‖g‖ ^ 2 := by positivity
      nlinarith)
    have h7 := mul_le_mul_of_nonneg_left h6 hu0
    have h8 : u = s ^ 2 * (m ^ 2 * ‖g‖ ^ 2 / 2) := by rw [hu]; ring
    rw [h8] at h7 h4 h5
    nlinarith
  set K := (m ^ 2 * ‖g‖ ^ 2 / 2) * Real.exp (m ^ 2 * ‖g‖ ^ 2 / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hm2 : 0 < m ^ 2 := by positivity
  set s₀ := min 1 (m ^ 2 / (2 * (K + 1))) with hs₀
  have hs0 : 0 < s₀ := lt_min one_pos (by positivity)
  have h9 := h3 s₀ hs0 (min_le_left _ _)
  rw [mul_assoc, ← hK] at h9
  have h10 : s₀ * (2 * (K + 1)) ≤ m ^ 2 := by
    have := min_le_right 1 (m ^ 2 / (2 * (K + 1)))
    rwa [← hs₀, le_div_iff₀ (by positivity)] at this
  nlinarith [mul_pos hs0 hs0, mul_nonneg hs0.le hK0]

/-! ### Cameron–Martin 公式 -/

theorem cm (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (x + g.c) ∂(stdγ ℕ) = ∫⁻ x, F x * ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2)) ∂(stdγ ℕ) := by
  classical
  have hml := g.lin_meas
  have hd : Measurable fun x => ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2)) := by fun_prop
  have h1 : ∀ c : ℕ → ℝ, (stdγ ℕ).map (fun x => x + c) = Measure.infinitePi fun i => gaussianReal (c i) 1 := fun c => by
    have := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1) (f := fun i x => x + c i) fun i => by fun_prop
    refine Eq.trans this ?_
    congr 1; funext i
    rw [gaussianReal_map_add_const, zero_add]
  have h2 : (stdγ ℕ).withDensity (fun x => ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2))) = Measure.infinitePi fun i => gaussianReal (g.c i) 1 := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    set A : Set (ℕ → ℝ) := Set.pi (s : Set ℕ) t with hA
    have hms : MeasurableSet A := .pi s.countable_toSet fun _ _ => ht _
    rw [withDensity_apply _ hms]
    -- 有限支的情形
    have h3 : ∀ j, ∫⁻ x in A, ENNReal.ofReal (Real.exp (g.p (g.N j) x)) ∂(stdγ ℕ) =
        ENNReal.ofReal (Real.exp (g.s (g.N j) / 2)) * ∏ i ∈ s, gaussianReal ((g.ic 0 (g.N j)).c i) 1 (t i) := fun j => by
      have h4 := cm_std (g.ic 0 (g.N j)) (A.indicator 1) (measurable_one.indicator hms)
      have h5 : ∫⁻ x, A.indicator 1 (x + (g.ic 0 (g.N j)).c) ∂(stdγ ℕ) = ∏ i ∈ s, gaussianReal ((g.ic 0 (g.N j)).c i) 1 (t i) := by
        have hmA : Measurable (A.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) := measurable_one.indicator hms
        have hma : Measurable fun x : ℕ → ℝ => x + (g.ic 0 (g.N j)).c := by fun_prop
        rw [← lintegral_map hmA hma, h1, lintegral_indicator_one hms, hA, Measure.infinitePi_pi _ fun i _ => ht i]
      rw [← h5, h4, ← lintegral_indicator hms, ← lintegral_const_mul]
      · refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            p_eq, g.ic_norm' (Nat.zero_le _), g.s0]
          congr 2; ring
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, mul_zero]
      · have := (g.ic 0 (g.N j)).lin_meas
        exact (measurable_one.indicator hms).mul (by fun_prop)
    -- 取极限
    have h4 : Tendsto (fun j => ∫⁻ x in A, ENNReal.ofReal (Real.exp (g.p (g.N j) x)) ∂(stdγ ℕ)) atTop
        (𝓝 (∫⁻ x in A, ENNReal.ofReal (Real.exp (g.lin x)) ∂(stdγ ℕ))) := by
      have i1 := (g.gau 1).1; simp only [one_mul] at i1
      have i2 : ∀ j, Integrable (fun x => Real.exp (g.p (g.N j) x)) (stdγ ℕ) := fun j => by have := (g.p_exp (g.N j) 1).1; simpa only [one_mul] using this
      have e1 : ∀ j, ∫⁻ x in A, ENNReal.ofReal (Real.exp (g.p (g.N j) x)) ∂(stdγ ℕ) = ENNReal.ofReal (∫ x in A, Real.exp (g.p (g.N j) x) ∂(stdγ ℕ)) := fun j =>
        (ofReal_integral_eq_lintegral_ofReal (i2 j).integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
      have e2 : ∫⁻ x in A, ENNReal.ofReal (Real.exp (g.lin x)) ∂(stdγ ℕ) = ENNReal.ofReal (∫ x in A, Real.exp (g.lin x) ∂(stdγ ℕ)) :=
        (ofReal_integral_eq_lintegral_ofReal i1.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
      simp only [e1, e2]
      refine ENNReal.tendsto_ofReal (tendsto_setIntegral_of_L1 _ i1.aestronglyMeasurable (Eventually.of_forall i2) ?_ A)
      refine (g.exp_L1 1).congr fun j => lintegral_congr fun x => ?_
      rw [← enorm_neg]; congr 1; simp only [one_mul]; ring
    have h5 : Tendsto (fun j => ∫⁻ x in A, ENNReal.ofReal (Real.exp (g.p (g.N j) x)) ∂(stdγ ℕ)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (g.S / 2)) * ∏ i ∈ s, gaussianReal (g.c i) 1 (t i))) := by
      obtain ⟨M, hM⟩ := s.exists_nat_subset_range
      have e : ∀ᶠ j in atTop, ENNReal.ofReal (Real.exp (g.s (g.N j) / 2)) * ∏ i ∈ s, gaussianReal (g.c i) 1 (t i) =
          ∫⁻ x in A, ENNReal.ofReal (Real.exp (g.p (g.N j) x)) ∂(stdγ ℕ) := by
        filter_upwards [eventually_ge_atTop M] with j hj
        rw [h3]; congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have : i < g.N j := (Finset.mem_range.1 (hM hi)).trans_le (hj.trans g.N_mono.le_apply)
        rw [show (g.ic 0 (g.N j)).c i = g.c i from if_pos (Finset.mem_Ico.2 ⟨Nat.zero_le _, this⟩)]
      refine Tendsto.congr' e ?_
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr (ENNReal.prod_lt_top fun i _ => measure_lt_top _ _).ne)
      exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ((g.s_lim.comp g.N_mono.tendsto_atTop).div_const 2))
    have h6 := tendsto_nhds_unique h4 h5
    have e : ∀ x, ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2)) = ENNReal.ofReal (Real.exp (-(g.S / 2))) * ENNReal.ofReal (Real.exp (g.lin x)) := fun x => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, norm_sq]; congr 2; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop), h6, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  rw [← lintegral_map hF (by fun_prop : Measurable fun x : ℕ → ℝ => x + g.c), h1, ← h2, lintegral_withDensity_eq_lintegral_mul _ hd hF]
  exact lintegral_congr fun x => mul_comm _ _

end LS

/-- **高斯胞腔，平移的方向是平方可和的序列。** -/
noncomputable def lsCell : GCell (ℕ → ℝ) LS where
  γ := stdγ ℕ
  prob := inferInstance
  emb g := g.c
  lin g := g.lin
  lin_meas g := g.lin_meas
  rot _ _ h := rot_std h
  cm g F hF := g.cm F hF
  lin_add g := g.ae_Con.mono fun _ h => g.lin_add h
  gau g := g.gau
  mean g := g.mean

end Reveal

end ConformalPhi4
