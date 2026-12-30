/-
白噪声空间中的向量：`k_{l,x}(τ,y) = ∂^l S_τ(x - y)`，以及它们在 `τ > T` 上的 `L²` 界。
-/
import ConformalPhi4.RieszG
import ConformalPhi4.NoiseLin
import ConformalPhi4.CellField

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal

namespace CD

variable (D : CD)

/-- `k_{l,x}(τ,y) = ∂^l S_τ(x - y)`，`τ > 0`。 -/
noncomputable def kS (l : List (Fin 3)) (x : E3) (p : ℝ × E3) : ℝ := if 0 < p.1 then (pw l (D.S p.1) : E3 → ℝ) (x - p.2) else 0

lemma kS_joint (l : List (Fin 3)) : Measurable fun q : E3 × (ℝ × E3) => D.kS l q.1 q.2 := by
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) ?_ measurable_const
  simp only [pw_S]
  refine ((measurable_fst.comp measurable_snd).pow_const _).mul ?_
  have h1 : Measurable fun q : (E3 × (ℝ × E3)) × E3 => (pw l D.ρ : E3 → ℝ) q.2 * (D.g : E3 → ℝ) (q.1.2.1⁻¹ • (q.1.1 - q.1.2.2 - q.2)) := by
    have a1 := (sm_cont (pw l D.ρ)).measurable
    have a2 := (sm_cont D.g).measurable
    fun_prop
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma kS_meas (l : List (Fin 3)) (x : E3) : Measurable (D.kS l x) := (D.kS_joint l).comp measurable_prodMk_left

/-- 固定 `τ` 时对 `y` 积分。 -/
lemma kS_slice (l : List (Fin 3)) (x : E3) {τ B r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hB : ∀ z, |(pw l (D.S τ) : E3 → ℝ) z| ≤ B) (hs : τ / 4 + 1 / 16 ≤ r) :
    ∫⁻ y, ENNReal.ofReal (D.kS l x (τ, y) ^ 2) ≤ ENNReal.ofReal (B ^ 2 * (2 * r) ^ 3) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : ∀ y, ENNReal.ofReal (D.kS l x (τ, y) ^ 2) ≤ (Metric.closedBall x r).indicator (fun _ => ENNReal.ofReal (B ^ 2)) y := fun y => by
    simp only [kS, if_pos hτ]
    by_cases hy : y ∈ Metric.closedBall x r
    · rw [indicator_of_mem hy, ← sq_abs]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hB _) 2)
    · rw [indicator_of_notMem hy, D.S_supp hτ (by
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, not_le] at hy; linarith) l]
      simp
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, Real.volume_pi_closedBall _ hr, Fintype.card_fin, ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- `|∂^l S_τ|` 的常数。 -/
noncomputable def cS (l : List (Fin 3)) : ℝ := |D.sρ l * n1 D.g| + |n1 D.ρ * D.sg l|

lemma cS_nonneg (l : List (Fin 3)) : 0 ≤ D.cS l := by unfold cS; positivity

lemma S_big (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (z : E3) : |(pw l (D.S τ) : E3 → ℝ) z| ≤ D.cS l * τ ^ (-(D.Δ + 2 + l.length)) := by
  refine (D.S_bd1 l hτ z).trans ?_
  rw [show -D.Δ - 2 - (l.length : ℝ) = -(D.Δ + 2 + l.length) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold cS; linarith [le_abs_self (n1 D.ρ * D.sg l), abs_nonneg (D.sρ l * n1 D.g)]

lemma S_small (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (z : E3) : |(pw l (D.S τ) : E3 → ℝ) z| ≤ D.cS l * τ ^ (1 - D.Δ) := by
  refine (D.S_bd0 l hτ z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold cS; linarith [le_abs_self (D.sρ l * n1 D.g), abs_nonneg (n1 D.ρ * D.sg l)]

/-- 限制到 `τ > T`。 -/
noncomputable def kT (T : ℝ) (l : List (Fin 3)) (x : E3) : ℝ × E3 → ℝ := {p : ℝ × E3 | T < p.1}.indicator (D.kS l x)

lemma gtT_meas (T : ℝ) : MeasurableSet {p : ℝ × E3 | T < p.1} := measurableSet_lt measurable_const measurable_fst

/-- **`τ > T ≥ 1` 的部分。** -/
theorem kT_sq (l : List (Fin 3)) (x : E3) {T : ℝ} (hT : 1 ≤ T) :
    ∫⁻ p, ENNReal.ofReal (D.kT T l x p ^ 2) ≤ ENNReal.ofReal (D.cS l ^ 2 * T ^ (-(2 * (D.Δ + l.length)))) := by
  have hT0 : 0 < T := by linarith
  have hm : Measurable fun p => ENNReal.ofReal (D.kT T l x p ^ 2) := (((D.kS_meas l x).indicator (gtT_meas T)).pow_const 2).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hl : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hΔ := D.hΔ
  set s : ℝ := 2 * (D.Δ + l.length) with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have h1 : ∀ τ, ∫⁻ y, ENNReal.ofReal (D.kT T l x (τ, y) ^ 2) ≤ (Ioi T).indicator (fun τ => ENNReal.ofReal (D.cS l ^ 2 * τ ^ (-(s + 1)))) τ := fun τ => by
    by_cases hτ : τ ∈ Ioi T
    · have hτ0 : 0 < τ := hT0.trans hτ
      have hτ1 : 1 ≤ τ := hT.trans (le_of_lt hτ)
      rw [indicator_of_mem hτ]
      have e : ∀ y, D.kT T l x (τ, y) = D.kS l x (τ, y) := fun y => indicator_of_mem (show (τ, y) ∈ {p : ℝ × E3 | T < p.1} from hτ) _
      simp only [e]
      refine (D.kS_slice l x (r := τ / 2) hτ0 (by linarith) (D.S_big l hτ0) (by linarith)).trans (le_of_eq ?_)
      congr 1
      have k1 : (τ ^ (-(D.Δ + 2 + (l.length : ℝ)))) ^ 2 = τ ^ (-(2 * (D.Δ + 2 + l.length))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; congr 1; push_cast; ring
      have k2 : (2 * (τ / 2)) ^ 3 = τ ^ (3 : ℝ) := by rw [mul_div_cancel₀ _ two_ne_zero, ← Real.rpow_natCast]; norm_num
      rw [mul_pow, k1, k2, mul_assoc, ← Real.rpow_add hτ0]; congr 2; rw [hs]; ring
    · rw [indicator_of_notMem hτ]
      have e : ∀ y, D.kT T l x (τ, y) = 0 := fun y => indicator_of_notMem (show (τ, y) ∉ {p : ℝ × E3 | T < p.1} from hτ) _
      simp [e]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) hT0).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : T < τ) => by have : 0 < τ := hT0.trans hτ; positivity), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hT0]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [show -(s + 1) + 1 = -s by ring, neg_div_neg_eq, div_le_iff₀ (by linarith)]
  exact le_mul_of_one_le_right (by positivity) hs1.le

/-- `L²` 范数的平方，不依赖 `x`。 -/
noncomputable def cK (l : List (Fin 3)) : ℝ := D.cS l ^ 2 * 3 / (3 - 2 * D.Δ)

/-- **全部 `τ`。** -/
theorem kS_sq (l : List (Fin 3)) (x : E3) : ∫⁻ p, ENNReal.ofReal (D.kS l x p ^ 2) ≤ ENNReal.ofReal (D.cK l) := by
  have hm : Measurable fun p => ENNReal.ofReal (D.kS l x p ^ 2) := ((D.kS_meas l x).pow_const 2).ennreal_ofReal
  have h0 : ∫⁻ p, ENNReal.ofReal (D.kS l x p ^ 2) = (∫⁻ p in {p : ℝ × E3 | 1 < p.1}ᶜ, ENNReal.ofReal (D.kS l x p ^ 2)) + ∫⁻ p, ENNReal.ofReal (D.kT 1 l x p ^ 2) := by
    have e : (fun p => ENNReal.ofReal (D.kT 1 l x p ^ 2)) = {p : ℝ × E3 | 1 < p.1}.indicator fun p => ENNReal.ofReal (D.kS l x p ^ 2) := by
      funext p; unfold kT
      by_cases h : p ∈ {p : ℝ × E3 | 1 < p.1}
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    rw [e, lintegral_indicator (gtT_meas 1), add_comm, lintegral_add_compl _ (gtT_meas 1)]
  have hΔ := D.hΔ
  have hΔ' := D.hΔ'
  have h2 : ∫⁻ p in {p : ℝ × E3 | 1 < p.1}ᶜ, ENNReal.ofReal (D.kS l x p ^ 2) ≤ ENNReal.ofReal (D.cS l ^ 2 / (3 - 2 * D.Δ)) := by
    rw [← lintegral_indicator (gtT_meas 1).compl, Measure.volume_eq_prod, lintegral_prod _ (hm.indicator (gtT_meas 1).compl).aemeasurable]
    have h1 : ∀ τ, ∫⁻ y, {p : ℝ × E3 | 1 < p.1}ᶜ.indicator (fun p => ENNReal.ofReal (D.kS l x p ^ 2)) (τ, y) ≤ (Ioc (0 : ℝ) 1).indicator (fun τ => ENNReal.ofReal (D.cS l ^ 2 * τ ^ (2 - 2 * D.Δ))) τ := fun τ => by
      by_cases hτ : τ ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hτ]
        have e : ∀ y, {p : ℝ × E3 | 1 < p.1}ᶜ.indicator (fun p => ENNReal.ofReal (D.kS l x p ^ 2)) (τ, y) = ENNReal.ofReal (D.kS l x (τ, y) ^ 2) := fun y =>
          indicator_of_mem (show (τ, y) ∉ {p : ℝ × E3 | 1 < p.1} from not_lt.2 hτ.2) _
        simp only [e]
        refine (D.kS_slice l x (r := 1 / 2) hτ.1 (by norm_num) (D.S_small l hτ.1) (by linarith [hτ.2])).trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast (τ ^ (1 - D.Δ)), ← Real.rpow_mul hτ.1.le]; norm_num
        congr 3; ring
      · rw [indicator_of_notMem hτ]
        have e : ∀ y, {p : ℝ × E3 | 1 < p.1}ᶜ.indicator (fun p => ENNReal.ofReal (D.kS l x p ^ 2)) (τ, y) = 0 := fun y => by
          by_cases h1 : 1 < τ
          · exact indicator_of_notMem (fun h : (τ, y) ∈ {p : ℝ × E3 | 1 < p.1}ᶜ => h h1) _
          · rw [indicator_of_mem (show (τ, y) ∈ {p : ℝ × E3 | 1 < p.1}ᶜ from h1)]
            have h3 : ¬ 0 < τ := fun h3 => hτ ⟨h3, not_lt.1 h1⟩
            simp [kS, h3]
        simp [e]
    refine (lintegral_mono h1).trans ?_
    have hii : IntegrableOn (fun τ : ℝ => τ ^ (2 - 2 * D.Δ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal (hii.const_mul _)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => by have : 0 < τ := hτ.1; positivity), integral_const_mul,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.one_rpow, Real.zero_rpow (by linarith), show 2 - 2 * D.Δ + 1 = 3 - 2 * D.Δ by ring]; ring
  have h3 := D.kT_sq l x le_rfl
  rw [Real.one_rpow, mul_one] at h3
  rw [h0]
  refine (add_le_add h2 h3).trans ?_
  rw [← ENNReal.ofReal_add (by have : 0 < 3 - 2 * D.Δ := by linarith
                               positivity) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold cK
  have h4 : 0 < 3 - 2 * D.Δ := by linarith
  rw [div_add' _ _ _ h4.ne', div_le_div_iff_of_pos_right h4]
  nlinarith [sq_nonneg (D.cS l)]

lemma mem_of_sq {f : ℝ × E3 → ℝ} (hf : Measurable f) {C : ℝ} (h : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ≤ ENNReal.ofReal C) : MemLp f 2 (volume : Measure (ℝ × E3)) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ⟨(hf.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]; exact h.trans_lt ENNReal.ofReal_lt_top⟩

lemma kS_mem (l : List (Fin 3)) (x : E3) : MemLp (D.kS l x) 2 (volume : Measure (ℝ × E3)) := mem_of_sq (D.kS_meas l x) (D.kS_sq l x)

/-- 限制到可测集 `A` 上的向量。 -/
noncomputable def vA (A : Set (ℝ × E3)) (hA : MeasurableSet A) (v : HW) : HW := ((Lp.memLp v).indicator hA).toLp

/-- `L²` 元的范数由平方积分控制。 -/
lemma norm_of_sq {f : ℝ × E3 → ℝ} (hf : MemLp f 2 (volume : Measure (ℝ × E3))) {C : ℝ} (hC : 0 ≤ C) (h : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ≤ ENNReal.ofReal C) : ‖hf.toLp‖ ^ 2 ≤ C := by
  have h0 : ‖hf.toLp‖ ^ 2 = ∫ p, f p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun p hp => ?_)
    simp only [hp]; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [h0, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) ((memLp_two_iff_integrable_sq hf.1).1 hf).1]
  exact ENNReal.toReal_le_of_le_ofReal hC h

end CD

end FC

end Flow

end ConformalPhi4
