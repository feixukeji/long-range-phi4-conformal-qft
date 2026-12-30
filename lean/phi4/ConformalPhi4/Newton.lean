/-
三维的 Newton 位势与幂函数的可积性。

* `eu x = |x|₂`（欧氏范数）；`E3` 的范数是上确界范数，`‖x‖ ≤ eu x ≤ 2‖x‖`。
* `newton`：`∫ |z|⁻¹ (-Δκ)(z) dz = c κ(0)`，`c > 0`，`κ` 光滑紧支。
-/
import ConformalPhi4.SmConv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

lemma sum_ap {ι : Type*} (s : Finset ι) (f : ι → Sm) (x : E3) : ((∑ i ∈ s, f i : Sm) : E3 → ℝ) x = ∑ i ∈ s, (f i : E3 → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- `|x|₂²`。 -/
def r2 (x : E3) : ℝ := ∑ i, x i ^ 2

/-- `|x|₂`。 -/
noncomputable def eu (x : E3) : ℝ := √(r2 x)

lemma r2_nonneg (x : E3) : 0 ≤ r2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma eu_nonneg (x : E3) : 0 ≤ eu x := Real.sqrt_nonneg _
lemma eu_sq (x : E3) : eu x ^ 2 = r2 x := Real.sq_sqrt (r2_nonneg x)

lemma r2_ge (x : E3) : ‖x‖ ^ 2 ≤ r2 x := by
  have h : ‖x‖ ≤ eu x := (pi_norm_le_iff_of_nonneg (eu_nonneg x)).2 fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← eu_sq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma le_eu (x : E3) : ‖x‖ ≤ eu x := Real.le_sqrt_of_sq_le (r2_ge x)

lemma r2_le (x : E3) : r2 x ≤ 3 * ‖x‖ ^ 2 := by
  have : ∀ i : Fin 3, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) 2
  calc _ ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp

lemma eu_le (x : E3) : eu x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (r2_le x).trans ?_⟩
  nlinarith [sq_nonneg ‖x‖]

lemma eu_pos {x : E3} (hx : x ≠ 0) : 0 < eu x := (norm_pos_iff.2 hx).trans_le (le_eu x)

lemma eu_cont : Continuous eu := by unfold eu r2; fun_prop

lemma r2_smul (t : ℝ) (x : E3) : r2 (t • x) = t ^ 2 * r2 x := by
  simp only [r2, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma eu_smul {t : ℝ} (ht : 0 ≤ t) (x : E3) : eu (t • x) = t * eu x := by
  rw [eu, r2_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]; rfl

lemma eu_neg (x : E3) : eu (-x) = eu x := by simp [eu, r2]

lemma r2_diff (x : E3) : HasFDerivAt r2 (∑ i, (2 * x i) • (ContinuousLinearMap.proj i : E3 →L[ℝ] ℝ)) x := by
  unfold r2
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
  simpa using h

/-- Laplace 算子。 -/
noncomputable def lap (f : Sm) : Sm := ∑ ν, pd ν (pd ν f)

lemma lap_apply (f : Sm) (x : E3) : (lap f : E3 → ℝ) x = ∑ ν, (pd ν (pd ν f) : E3 → ℝ) x := by
  rw [lap, sum_ap]

/-- `(|x|² + a²)^p`。 -/
noncomputable def Rp (a p : ℝ) (ha : 0 < a) : Sm := ⟨fun x => (r2 x + a ^ 2) ^ p, by
  refine (contDiff_iff_contDiffAt (𝕜 := ℝ) (E := E3) (F := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).2 fun x => ?_
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E3 => r2 x + a ^ 2) x := by unfold r2; fun_prop
  exact h1.rpow_const_of_ne (by have := r2_nonneg x; positivity)⟩

/-- 坐标函数。 -/
def crdS (ν : Fin 3) : Sm := ⟨fun x => x ν, (contDiff_apply ℝ ℝ ν : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E3 => x ν)⟩

lemma pd_Rp (a p : ℝ) (ha : 0 < a) (ν : Fin 3) (x : E3) : (pd ν (Rp a p ha) : E3 → ℝ) x = 2 * p * x ν * (r2 x + a ^ 2) ^ (p - 1) := by
  rw [pd_apply]
  have hp : r2 x + a ^ 2 ≠ 0 := by have := r2_nonneg x; positivity
  have h := ((r2_diff x).add_const (a ^ 2)).rpow_const (p := p) (Or.inl hp)
  have h2 : HasFDerivAt (Rp a p ha : E3 → ℝ) _ x := h
  rw [h2.fderiv]
  simp [Pi.single_apply]
  ring

lemma lap_Rp (a p : ℝ) (ha : 0 < a) (x : E3) : (lap (Rp a p ha) : E3 → ℝ) x =
    (4 * p ^ 2 + 2 * p) * (r2 x + a ^ 2) ^ (p - 1) - 4 * p * (p - 1) * a ^ 2 * (r2 x + a ^ 2) ^ (p - 2) := by
  have hpos : 0 < r2 x + a ^ 2 := by have := r2_nonneg x; positivity
  have h1 : ∀ ν, (pd ν (pd ν (Rp a p ha)) : E3 → ℝ) x = 2 * p * (r2 x + a ^ 2) ^ (p - 1) + 4 * p * (p - 1) * x ν ^ 2 * (r2 x + a ^ 2) ^ (p - 2) := by
    intro ν
    have e : (pd ν (Rp a p ha) : E3 → ℝ) = fun x => 2 * p * x ν * (r2 x + a ^ 2) ^ (p - 1) := funext fun x => pd_Rp a p ha ν x
    rw [pd_apply, e]
    have k1 : HasFDerivAt (fun x : E3 => 2 * p * x ν) ((2 * p) • (ContinuousLinearMap.proj ν : E3 →L[ℝ] ℝ)) x := (hasFDerivAt_apply (𝕜 := ℝ) ν x).const_mul (2 * p)
    have k2 := ((r2_diff x).add_const (a ^ 2)).rpow_const (p := p - 1) (Or.inl hpos.ne')
    have k3 : HasFDerivAt (fun x : E3 => 2 * p * x ν * (r2 x + a ^ 2) ^ (p - 1)) _ x := k1.mul k2
    rw [k3.fderiv]
    simp [Pi.single_apply]
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  rw [lap_apply, Finset.sum_congr rfl fun ν _ => h1 ν, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.sum_mul, ← Finset.mul_sum, show ∑ ν, x ν ^ 2 = r2 x from rfl]
  have h2 : r2 x * (r2 x + a ^ 2) ^ (p - 2) = (r2 x + a ^ 2) ^ (p - 1) - a ^ 2 * (r2 x + a ^ 2) ^ (p - 2) := by
    have : (r2 x + a ^ 2) ^ (p - 1) = (r2 x + a ^ 2) * (r2 x + a ^ 2) ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [this]; ring
  rw [mul_assoc (4 * p * (p - 1)) (r2 x), h2]
  simp only [nsmul_eq_mul]; push_cast; ring

/-! ### 幂的可积性 -/

lemma fr3 : Module.finrank ℝ E3 = 3 := by simp

/-- `‖x‖^{-s}` 在原点附近可积，`s < 3`。 -/
lemma int_near {s : ℝ} (hs : s < 3) (R : ℝ) : IntegrableOn (fun x : E3 => ‖x‖ ^ (-s)) (Metric.closedBall 0 R) := by
  have h1 : Integrable (fun x : E3 => (Iic R).indicator (fun y : ℝ => y ^ (-s)) ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure E3)) (f := (Iic R).indicator fun y : ℝ => y ^ (-s)), fr3]
    have h2 : IntegrableOn (fun y : ℝ => y ^ (2 - s)) (Ioc 0 (max R 0)) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max R 0) (by linarith : -1 < 2 - s)).1
      exact this
    have h3 : IntegrableOn ((Iic R).indicator fun y : ℝ => y ^ (2 - s)) (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Iic]
      exact h2.mono_set fun y hy => ⟨hy.2, le_max_of_le_left hy.1⟩
    refine h3.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy : (0 : ℝ) < y := hy
    by_cases hR : y ∈ Iic R
    · simp only [indicator_of_mem hR, smul_eq_mul]
      rw [← Real.rpow_natCast y (3 - 1), ← Real.rpow_add hy]; norm_num [sub_eq_add_neg]
    · simp [indicator_of_notMem hR]
  rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  refine h1.congr (ae_of_all _ fun x => ?_)
  show (Iic R).indicator (fun y : ℝ => y ^ (-s)) ‖x‖ = _
  by_cases hx : ‖x‖ ≤ R
  · rw [indicator_of_mem (show ‖x‖ ∈ Iic R from hx), indicator_of_mem (by simpa using hx)]
  · rw [indicator_of_notMem (show ‖x‖ ∉ Iic R from hx), indicator_of_notMem (by simpa using hx)]

lemma int_far {s : ℝ} (hs : 3 < s) {R : ℝ} (hR : 0 < R) : IntegrableOn (fun x : E3 => ‖x‖ ^ (-s)) {x | R ≤ ‖x‖} := by
  have hm : MeasurableSet {x : E3 | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have h1 : Integrable (fun x : E3 => (1 + ‖x‖) ^ (-s)) volume := integrable_one_add_norm (by rw [fr3]; exact_mod_cast hs)
  refine Integrable.mono' ((h1.const_mul (((1 + R) / R) ^ s)).integrableOn) (measurable_norm.pow_const _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hm).2 (ae_of_all _ fun x (hx : R ≤ ‖x‖) => ?_)
  have hx0 : 0 < ‖x‖ := hR.trans_le hx
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hR.le]
  rw [← Real.inv_rpow hx0.le, ← Real.inv_rpow (by positivity), ← Real.div_rpow (by positivity) hR.le, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  rw [div_mul_eq_mul_div, inv_eq_one_div, div_le_div_iff₀ hx0 hR, one_mul, mul_assoc]
  have : (1 + ‖x‖)⁻¹ * ‖x‖ * (1 + R) ≥ R := by
    rw [mul_assoc, ge_iff_le, le_inv_mul_iff₀ (by positivity)]; nlinarith
  linarith

lemma eu_rpow_le {s : ℝ} (hs : 0 ≤ s) (x : E3) : eu x ^ (-s) ≤ ‖x‖ ^ (-s) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [eu, r2]
  · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx) (le_eu x) (by linarith)

lemma eu_meas (s : ℝ) : Measurable fun x : E3 => eu x ^ s := eu_cont.measurable.pow_const s

lemma eu_near {s : ℝ} (h0 : 0 ≤ s) (hs : s < 3) (R : ℝ) : IntegrableOn (fun x : E3 => eu x ^ (-s)) (Metric.closedBall 0 R) :=
  (int_near hs R).mono' (eu_meas _).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg x) _)]; exact eu_rpow_le h0 x)

lemma eu_far {s : ℝ} (hs : 3 < s) {R : ℝ} (hR : 0 < R) : IntegrableOn (fun x : E3 => eu x ^ (-s)) {x | R ≤ ‖x‖} :=
  (int_far hs hR).mono' (eu_meas _).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg x) _)]; exact eu_rpow_le (by linarith) x)

/-- 局部可积。 -/
lemma eu_li {s : ℝ} (h0 : 0 ≤ s) (hs : s < 3) : LocallyIntegrable (fun x : E3 => eu x ^ (-s)) volume := fun x =>
  ⟨Metric.closedBall 0 (‖x‖ + 1), mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_sub_norm_le y x; linarith, eu_near h0 hs _⟩

/-- 与连续紧支函数的积可积。 -/
lemma eu_mul {s : ℝ} (h0 : 0 ≤ s) (hs : s < 3) {f : E3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : Integrable (fun x => eu x ^ (-s) * f x) volume :=
  (eu_li h0 hs).integrable_smul_right_of_hasCompactSupport hf hc

/-! ### Newton 位势 -/

lemma lap_cpt {κ : Sm} (h : Cs κ) : Cs (lap κ) := by
  have h1 : ∀ ν, HasCompactSupport (pd ν (pd ν κ) : E3 → ℝ) := fun ν => pd_cpt (pd_cpt h ν) ν
  have : (lap κ : E3 → ℝ) = fun x => ∑ ν, (pd ν (pd ν κ) : E3 → ℝ) x := funext fun x => lap_apply κ x
  unfold Cs; rw [this]
  simp only [Fin.sum_univ_three]
  exact ((h1 0).add (h1 1)).add (h1 2)

lemma lap_cvl {ρ h : Sm} (hρ : Cs ρ) : cvl (lap ρ) h = cvl ρ (lap h) := by
  have e1 : cvl (lap ρ) h = ∑ ν, cvl (pd ν (pd ν ρ)) h := by
    ext x
    rw [cvl_apply (lap_cpt hρ), sum_ap]
    simp only [cvl_apply (pd_cpt (pd_cpt hρ _) _)]
    rw [← integral_finsetSum _ fun ν _ => cvl_int (pd_cpt (pd_cpt hρ _) _) x]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [lap_apply, Finset.sum_mul])
  have e2 : cvl ρ (lap h) = ∑ ν, cvl ρ (pd ν (pd ν h)) := by
    ext x
    rw [cvl_apply hρ, sum_ap]
    simp only [cvl_apply hρ]
    rw [← integral_finsetSum _ fun ν _ => cvl_int hρ x]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [lap_apply, Finset.mul_sum])
  rw [e1, e2]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← pd_cvl_left (pd_cpt hρ ν), ← pd_cvl_left hρ, ← pd_cvl_right hρ, ← pd_cvl_right hρ]

/-- 常数 `∫ 3 (|z|²+1)^{-5/2} dz`（等于 `4π`）。 -/
noncomputable def cN : ℝ := ∫ z : E3, 3 * (r2 z + 1) ^ (-(5 / 2) : ℝ)

lemma cN_int : Integrable (fun z : E3 => 3 * (r2 z + 1) ^ (-(5 / 2) : ℝ)) volume := by
  have h1 : Integrable (fun x : E3 => (1 + ‖x‖ ^ 2) ^ (-(5 : ℝ) / 2)) volume := integrable_rpow_neg_one_add_norm_sq (by rw [fr3]; norm_num)
  refine (h1.const_mul 3).mono' (((by unfold r2; fun_prop : Measurable fun z : E3 => r2 z + 1).pow_const _).const_mul 3).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have := r2_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [show (-(5 / 2) : ℝ) = -5 / 2 by norm_num]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by have := r2_ge x; linarith) (by norm_num)

lemma cN_pos : 0 < cN := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := 0) (by unfold r2; exact continuous_const.mul ((by fun_prop : Continuous fun z : E3 => ∑ i, z i ^ 2 + 1).rpow_const fun x => Or.inl (by have := r2_nonneg x; unfold r2 at this; positivity))) cN_int
    (fun z => by have := r2_nonneg z; positivity) (by simp [r2])

/-- **Newton 位势**：`∫ |z|⁻¹ (Δκ)(z) dz = -c κ(0)`。 -/
theorem newton {κ : Sm} (h : Cs κ) : ∫ z : E3, eu z ^ (-1 : ℝ) * (lap κ : E3 → ℝ) z = -(cN * (κ : E3 → ℝ) 0) := by
  have e1 : ∀ a : ℝ, 0 < a → ∫ z : E3, (r2 z + a ^ 2) ^ (-(1 / 2) : ℝ) * (lap κ : E3 → ℝ) z = -∫ z : E3, (3 * (r2 z + 1) ^ (-(5 / 2) : ℝ)) * (κ : E3 → ℝ) (a • z) := by
    intro a ha
    have h1 := congrArg (fun f : Sm => (f : E3 → ℝ) 0) (lap_cvl (h := Rp a (-(1 / 2)) ha) h)
    simp only [cvl_apply (lap_cpt h), cvl_apply h, zero_sub] at h1
    have h2 : ∀ z : E3, (Rp a (-(1 / 2)) ha : E3 → ℝ) (-z) = (r2 z + a ^ 2) ^ (-(1 / 2) : ℝ) := fun z => by
      show (r2 (-z) + a ^ 2) ^ (-(1 / 2) : ℝ) = _
      simp [r2]
    have h3 : ∀ z : E3, (lap (Rp a (-(1 / 2)) ha) : E3 → ℝ) (-z) = -(3 * a ^ 2 * (r2 z + a ^ 2) ^ (-(5 / 2) : ℝ)) := fun z => by
      rw [lap_Rp, show r2 (-z) = r2 z by simp [r2]]
      norm_num; try ring
    simp only [h2, h3] at h1
    have h4 := Measure.integral_comp_smul (volume : Measure E3) (fun z => (κ : E3 → ℝ) z * -(3 * a ^ 2 * (r2 z + a ^ 2) ^ (-(5 / 2) : ℝ))) a
    rw [fr3, abs_of_pos (by positivity), smul_eq_mul] at h4
    have h5 : ∫ z : E3, (κ : E3 → ℝ) z * -(3 * a ^ 2 * (r2 z + a ^ 2) ^ (-(5 / 2) : ℝ)) = a ^ 3 * ∫ x : E3, (κ : E3 → ℝ) (a • x) * -(3 * a ^ 2 * (r2 (a • x) + a ^ 2) ^ (-(5 / 2) : ℝ)) := by
      rw [h4, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    calc _ = ∫ z : E3, (lap κ : E3 → ℝ) z * (r2 z + a ^ 2) ^ (-(1 / 2) : ℝ) := integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      _ = _ := by
        rw [h1, h5, ← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        have hz := r2_nonneg z
        have k1 : (r2 (a • z) + a ^ 2) ^ (-(5 / 2) : ℝ) = (a ^ 5)⁻¹ * (r2 z + 1) ^ (-(5 / 2) : ℝ) := by
          rw [r2_smul, show a ^ 2 * r2 z + a ^ 2 = a ^ 2 * (r2 z + 1) by ring, Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a 5, ← Real.rpow_neg ha.le]; norm_num
        show a ^ 3 * ((κ : E3 → ℝ) (a • z) * -(3 * a ^ 2 * (r2 (a • z) + a ^ 2) ^ (-(5 / 2) : ℝ))) = -(3 * (r2 z + 1) ^ (-(5 / 2) : ℝ) * (κ : E3 → ℝ) (a • z))
        rw [k1]; field_simp
  -- 两边取极限
  have l1 : Tendsto (fun a : ℝ => ∫ z : E3, (r2 z + a ^ 2) ^ (-(1 / 2) : ℝ) * (lap κ : E3 → ℝ) z) (𝓝[>] 0) (𝓝 (∫ z : E3, eu z ^ (-1 : ℝ) * (lap κ : E3 → ℝ) z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖eu z ^ (-1 : ℝ) * (lap κ : E3 → ℝ) z‖) ?_ ?_ ((eu_mul (by norm_num) (by norm_num) (sm_cont (lap κ)) (lap_cpt h)).norm) ?_
    · refine eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => ?_
      exact ((sm_cont (Rp a (-(1 / 2)) ha)).mul (sm_cont (lap κ))).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => ?_
      have h0 : ∀ᵐ z : E3, z ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with z hz
      have hz2 := r2_nonneg z
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg z) _)]
      have : eu z ^ (-1 : ℝ) = r2 z ^ (-(1 / 2) : ℝ) := by rw [eu, Real.sqrt_eq_rpow, ← Real.rpow_mul hz2]; norm_num
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos (by rw [← eu_sq]; have := eu_pos hz; positivity) (by nlinarith) (by norm_num)
    · have h0 : ∀ᵐ z : E3, z ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with z hz
      have hz2 := r2_nonneg z
      have hp : 0 < r2 z := by rw [← eu_sq]; have := eu_pos hz; positivity
      have e : eu z ^ (-1 : ℝ) = (r2 z + 0 ^ 2) ^ (-(1 / 2) : ℝ) := by rw [eu, Real.sqrt_eq_rpow, ← Real.rpow_mul hz2]; norm_num
      rw [e]
      refine Tendsto.mul_const _ (Tendsto.rpow_const (tendsto_nhdsWithin_of_tendsto_nhds ?_) (Or.inl (by simpa using hp.ne')))
      exact (continuous_const.add (continuous_id.pow 2)).tendsto 0
  obtain ⟨M, hM⟩ := (sm_cont κ).bounded_above_of_compact_support h
  have l2 : Tendsto (fun a : ℝ => -∫ z : E3, (3 * (r2 z + 1) ^ (-(5 / 2) : ℝ)) * (κ : E3 → ℝ) (a • z)) (𝓝[>] 0) (𝓝 (-(cN * (κ : E3 → ℝ) 0))) := by
    refine Tendsto.neg ?_
    rw [cN, ← integral_mul_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 3 * (r2 z + 1) ^ (-(5 / 2) : ℝ) * M) ?_ ?_ (cN_int.mul_const M) ?_
    · exact Eventually.of_forall fun a => cN_int.aestronglyMeasurable.mul ((sm_cont κ).comp (continuous_const_smul a)).aestronglyMeasurable
    · refine Eventually.of_forall fun a => ae_of_all _ fun z => ?_
      have := r2_nonneg z
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    · refine ae_of_all _ fun z => Tendsto.const_mul _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have : Continuous fun a : ℝ => (κ : E3 → ℝ) (a • z) := (sm_cont κ).comp (continuous_id.smul continuous_const)
      have h3 := this.tendsto 0
      rwa [zero_smul] at h3
  exact tendsto_nhds_unique l1 (l2.congr' (eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => (e1 a ha).symm))

end FC

end Flow

end ConformalPhi4
