/-
两个一般的界：与场正交的线性泛函（平移为零），以及由 `𝒲 ≤ 1` 得到的粗界。
-/
import ConformalPhi4.GloF

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 由指数矩得平方的指数矩。 -/
lemma sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {X : Ω → ℝ} (hX : Measurable X) {N : ℝ} (hN : 0 < N)
    (h : ∀ a : ℝ, ∫⁻ u, ENNReal.ofReal (Real.exp (a * X u)) ∂P ≤ ENNReal.ofReal (Real.exp (a ^ 2 * N / 2))) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (X u ^ 2 / (4 * N))) ∂P ≤ 2 := by
  set c := √(1 / (2 * N)) with hc
  have hc2 : c ^ 2 = 1 / (2 * N) := Real.sq_sqrt (by positivity)
  have h1 : ∀ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2 / (4 * N))) = ∫⁻ t, ENNReal.ofReal (Real.exp ((c * t) * x)) ∂(gaussianReal 0 1) := fun x => by
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (c * x)
    have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c * x)
    rw [mgf] at h3
    simp only [id, NNReal.coe_one, zero_mul, zero_add, one_mul] at h3
    have e : ∀ t : ℝ, (c * t) * x = c * x * t := fun t => by ring
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun t => (Real.exp_pos _).le), h3]
    congr 2
    rw [mul_pow, hc2]; field_simp; ring
  simp only [h1]
  have hm : Measurable (Function.uncurry fun (u : Ω) (t : ℝ) => ENNReal.ofReal (Real.exp ((c * t) * X u))) := by
    exact (((measurable_const.mul measurable_snd).mul (hX.comp measurable_fst)).exp).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono fun t => h (c * t)).trans (le_trans (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_))) (gauss_sq le_rfl))
  rw [mul_pow, hc2]; field_simp; ring

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲)

/-- 线性泛函的指数矩。 -/
lemma X_expa (w : CD.HW) {N : ℝ} (hN : ‖w‖ ^ 2 ≤ N) (a : ℝ) : ∫⁻ u, ENNReal.ofReal (Real.exp (a * m.X w u)) ∂m.P ≤ ENNReal.ofReal (Real.exp (a ^ 2 * N / 2)) := by
  have h1 := m.X_exp (a • w + (0 : ℝ) • w)
  have h2 : ∫⁻ u, ENNReal.ofReal (Real.exp (a * m.X w u)) ∂m.P = ∫⁻ u, ENNReal.ofReal (Real.exp (m.X (a • w + (0 : ℝ) • w) u)) ∂m.P := by
    refine lintegral_congr_ae ?_
    filter_upwards [m.X_comb a 0 w w] with u hu
    rw [hu, zero_mul, add_zero]
  rw [h2, h1]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 := m.N_le (a • w + (0 : ℝ) • w)
  rw [zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h3
  rw [zero_smul, add_zero]
  have := mul_le_mul_of_nonneg_left hN (sq_nonneg a)
  linarith

include G in
/-- **由 `𝒲 ≤ 1` 得到的粗界**：`E_Q[X²] ≤ 4N ln(2/Z)`。 -/
theorem far_sq (w : CD.HW) {N : ℝ} (hN : ‖w‖ ^ 2 ≤ N) (hN0 : 0 < N) :
    ∫⁻ u, ENNReal.ofReal (m.X w u ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (4 * N * Real.log (2 / ZZ 𝒲) * ZZ 𝒲) := by
  have hXm := m.X_meas w
  have h1 := sub_sq hXm hN0 (X_expa w hN)
  have hZ := G.ZZ_pos; have hZ1 := G.ZZ_le
  set A := 2 / ZZ 𝒲 with hA
  have hA0 : 0 < A := by positivity
  have hA1 : 1 ≤ A := by rw [hA, le_div_iff₀ hZ]; linarith
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h2 : ∀ u, ENNReal.ofReal (m.X w u ^ 2 / (4 * N)) * 𝒲 u + 𝒲 u ≤ ENNReal.ofReal (Real.log A) * 𝒲 u + ENNReal.ofReal A⁻¹ * ENNReal.ofReal (Real.exp (m.X w u ^ 2 / (4 * N))) := fun u => by
    set y := m.X w u ^ 2 / (4 * N) with hy
    have hy0 : 0 ≤ y := by positivity
    have a1 : y + 1 ≤ Real.log A + A⁻¹ * Real.exp y := by
      have := Real.log_le_sub_one_of_pos (show 0 < A⁻¹ * Real.exp y by positivity)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp] at this
      linarith
    calc _ = ENNReal.ofReal (y + 1) * 𝒲 u := by rw [ENNReal.ofReal_add hy0 zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ ENNReal.ofReal (Real.log A + A⁻¹ * Real.exp y) * 𝒲 u := mul_le_mul_left (ENNReal.ofReal_le_ofReal a1) _
      _ = ENNReal.ofReal (Real.log A) * 𝒲 u + ENNReal.ofReal A⁻¹ * ENNReal.ofReal (Real.exp y) * 𝒲 u := by
        rw [ENNReal.ofReal_add hl (by positivity), add_mul, ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul_right (G.le1 u) _).trans (le_of_eq (mul_one _)))
  have h3 := lintegral_mono (μ := m.P) h2
  rw [lintegral_add_right _ G.meas, lintegral_add_left (G.meas.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, G.ZZ_eq] at h3
  have h4 : ENNReal.ofReal A⁻¹ * ∫⁻ u, ENNReal.ofReal (Real.exp (m.X w u ^ 2 / (4 * N))) ∂m.P ≤ ENNReal.ofReal (ZZ 𝒲) := by
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [hA]; field_simp
  have h5 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h3.trans (add_le_add le_rfl h4))
  have h6 : ∀ u, ENNReal.ofReal (m.X w u ^ 2) * 𝒲 u = ENNReal.ofReal (4 * N) * (ENNReal.ofReal (m.X w u ^ 2 / (4 * N)) * 𝒲 u) := fun u => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
  simp only [h6]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- 与场正交的平移不改变相互作用。 -/
lemma WW₀_shv (hR : (m.s.M : ℝ) + 1 ≤ m.Rg) (w : CD.HW) (hw : ∀ x : E3, ⟪w, m.s.D.kv [] x⟫ = 0) : ∀ᵐ u ∂m.P, m.WW₀ v (m.shv w u) = m.WW₀ v u := by
  filter_upwards [m.φ_sh w] with u hu
  unfold WW₀ VB.Gu
  congr 2
  refine Finset.prod_congr rfl fun x hx => ?_
  congr 2
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  refine (v.V0n ⟨0, a⟩).loc _ _ fun y hy => ?_
  rw [Finset.mem_singleton.1 hy]
  refine pn_zero m.s.odd.pos (U := Metric.ball 0 m.Rg) Metric.isOpen_ball (fun y hy => ?_) fun y hy => ?_
  · have h1 := m.shift_val w (mem_ball_zero_iff.1 hy)
    rw [hw y] at h1
    rw [hu]
    show (m.φ u : E3 → ℝ) y + (((m.s.D.GB m.K).K.tst (m.rT w) + ∑ c, (m.s.D.GG m.s.L c.1).K.tst (m.rc c w) : Sm) : E3 → ℝ) y = _
    rw [h1, add_zero]
  · rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := (m.s.M : ℝ) + 1 / 2) (by positivity)).2 fun k => ?_) (by linarith)
    have h1 := hy k
    have h2 : |((a k : ℤ) : ℝ)| ≤ m.s.M := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ha k))
    have e : ((ctr m.s.L ⟨0, a⟩ k : ℤ) : ℝ) = a k := by simp [ctr]
    rw [e] at h1
    have h3 := abs_sub_abs_le_abs_sub (y k) (a k : ℝ)
    rw [Real.norm_eq_abs]
    simp only [pow_zero] at h1
    linarith

/-- 与场正交的线性泛函的指数矩。 -/
lemma orth_exp (hR : (m.s.M : ℝ) + 1 ≤ m.Rg) (w : CD.HW) (hw : ∀ x : E3, ⟪w, m.s.D.kv [] x⟫ = 0) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (m.X w u)) * m.WW₀ v u ∂m.P ≤ ENNReal.ofReal (Real.exp (‖w‖ ^ 2 / 2)) * ENNReal.ofReal (ZZ (m.WW₀ v)) := by
  have h1 := m.cm w (m.WW₀_gw v).meas
  rw [lintegral_congr_ae (WW₀_shv hR w hw), (m.WW₀_gw v).ZZ_eq] at h1
  have h2 : ∀ u, ENNReal.ofReal (Real.exp (m.X w u)) * m.WW₀ v u = ENNReal.ofReal (Real.exp (m.N w / 2)) * (ENNReal.ofReal (Real.exp (m.X w u - m.N w / 2)) * m.WW₀ v u) := fun u => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 3; ring
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [m.N_le w]))) _

include G in
/-- **与场正交的线性泛函的二阶矩**：`E_Q[X²] ≤ 2K² + 32 e^{-K/2} e^{N/2} e^δ`。 -/
theorem orth_sq (hR : (m.s.M : ℝ) + 1 ≤ m.Rg) (w : CD.HW) (hw : ∀ x : E3, ⟪w, m.s.D.kv [] x⟫ = 0) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ u, ENNReal.ofReal (m.X w u ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (2 * K ^ 2 * ZZ 𝒲) + ENNReal.ofReal (32 * Real.exp (-K / 2) * Real.exp (‖w‖ ^ 2 / 2)) * ENNReal.ofReal (ZZ (m.WW₀ v)) := by
  have hXm := m.X_meas w
  have e1 := orth_exp (v := v) hR w hw
  have hw' : ∀ x : E3, ⟪-w, m.s.D.kv [] x⟫ = 0 := fun x => by rw [inner_neg_left, hw x, neg_zero]
  have e2 := orth_exp (v := v) hR (-w) hw'
  rw [norm_neg] at e2
  have e3 : ∫⁻ u, ENNReal.ofReal (Real.exp (-m.X w u)) * m.WW₀ v u ∂m.P = ∫⁻ u, ENNReal.ofReal (Real.exp (m.X (-w) u)) * m.WW₀ v u ∂m.P := by
    refine lintegral_congr_ae ?_
    filter_upwards [m.X_comb (-1) 0 w w] with u hu
    rw [show (-1 : ℝ) • w + (0 : ℝ) • w = -w by simp] at hu
    rw [hu]; congr 3; ring
  rw [← e3] at e2
  set c := 16 * Real.exp (-K / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ u, ENNReal.ofReal (m.X w u ^ 2) * 𝒲 u ≤ ENNReal.ofReal (2 * K ^ 2) * 𝒲 u + (ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (m.X w u)) * m.WW₀ v u) + ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (-m.X w u)) * m.WW₀ v u)) := fun u => by
    have h2 := sq_exp (y := m.X w u) (U := 0) le_rfl hK
    simp only [sub_zero] at h2
    set E1 := Real.exp (m.X w u); set E2 := Real.exp (-m.X w u)
    have h3 : (0 : ℝ) ≤ E1 := (Real.exp_pos _).le
    have h4 : (0 : ℝ) ≤ E2 := (Real.exp_pos _).le
    calc _ ≤ ENNReal.ofReal (2 * K ^ 2 + c * (E1 + E2)) * 𝒲 u := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
      _ = ENNReal.ofReal (2 * K ^ 2) * 𝒲 u + ENNReal.ofReal c * ((ENNReal.ofReal E1 + ENNReal.ofReal E2) * 𝒲 u) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul, ENNReal.ofReal_mul hc0, ENNReal.ofReal_add h3 h4, mul_assoc]
      _ ≤ ENNReal.ofReal (2 * K ^ 2) * 𝒲 u + ENNReal.ofReal c * ((ENNReal.ofReal E1 + ENNReal.ofReal E2) * m.WW₀ v u) :=
        add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right (G.le u) _) _)
      _ = _ := by rw [add_mul, mul_add]
  refine (lintegral_mono h1).trans ?_
  have hV := (m.WW₀_gw v).meas
  have m2 : Measurable fun u => ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (m.X w u)) * m.WW₀ v u) := (hXm.exp.ennreal_ofReal.mul hV).const_mul _
  rw [lintegral_add_left (G.meas.const_mul _), lintegral_add_left m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, G.ZZ_eq,
    ← ENNReal.ofReal_mul (by positivity)]
  refine add_le_add le_rfl ((add_le_add (mul_le_mul_right e1 _) (mul_le_mul_right e2 _)).trans (le_of_eq ?_))
  have e3 : ENNReal.ofReal (32 * Real.exp (-K / 2) * Real.exp (‖w‖ ^ 2 / 2)) = ENNReal.ofReal 2 * (ENNReal.ofReal c * ENNReal.ofReal (Real.exp (‖w‖ ^ 2 / 2))) := by
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; rw [hc]; ring
  rw [e3, ENNReal.ofReal_ofNat]; ring

end

end Md

end FC

end Flow

end ConformalPhi4
