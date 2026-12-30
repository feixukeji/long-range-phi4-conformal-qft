/-
命题 15.10：大涨落的和的期望。
-/
import ConformalPhi4.EnB

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {b : Sm} {K : SD.Cut s}

/-- 指数的截断。 -/
noncomputable def Fx (s : SD) (c : Blk) (ξ : Xc) : ℝ := if s.ϱ < s.D.om s.L (s.N + 2) c ξ then lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2 else 0

lemma Fx_meas (c : Blk) : Measurable (Fx s c) :=
  Measurable.ite (measurableSet_lt measurable_const (s.D.om_meas _ c)) (((s.D.om_meas _ c).pow_const 2).const_mul _) measurable_const

lemma Fx_nonneg (c : Blk) (ξ : Xc) : 0 ≤ Fx s c ξ := by have := lam_pos (s := s); unfold Fx; split_ifs <;> positivity

lemma exp_int (c : Blk) : Integrable (fun ξ => Real.exp (lam s * s.D.om s.L (s.N + 2) c ξ ^ 2)) (stdγ ℕ) ∧ ∫ ξ, Real.exp (lam s * s.D.om s.L (s.N + 2) c ξ ^ 2) ∂(stdγ ℕ) ≤ 2 * nw (s.N + 2) := by
  have hm : Measurable fun ξ => Real.exp (lam s * s.D.om s.L (s.N + 2) c ξ ^ 2) := (((s.D.om_meas _ c).pow_const 2).const_mul _).exp
  have h1 := s.D.om_exp (L3 s) (s.N + 2) c
  have hi : Integrable (fun ξ => Real.exp (lam s * s.D.om s.L (s.N + 2) c ξ ^ 2)) (stdγ ℕ) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have h2 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have h3 : ENNReal.ofReal (∫ ξ, Real.exp (lam s * s.D.om s.L (s.N + 2) c ξ ^ 2) ∂(stdγ ℕ)) ≤ ENNReal.ofReal (2 * nw (s.N + 2)) := by rw [h2]; exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (by have := nw_pos (s.N + 2); positivity)).1 h3

/-- 大涨落处的指数。 -/
lemma big_int (c : Blk) : Integrable (fun ξ => if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0) (stdγ ℕ) ∧
    ∫ ξ, (if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0) ∂(stdγ ℕ) ≤ qϱ s := by
  obtain ⟨h1, h2⟩ := exp_int (s := s) c
  have hl := lam_pos (s := s)
  have hϱ := s.ϱ1
  have hm : Measurable fun ξ => if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (s.D.om_meas _ c)) (((s.D.om_meas _ c).pow_const 2).const_mul _).exp measurable_const
  have hb : ∀ ξ, (if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0) ≤
      Real.exp (-(lam s / 2 * s.ϱ ^ 2)) * Real.exp (lam s * s.D.om s.L (s.N + 2) c ξ ^ 2) := fun ξ => by
    split_ifs with h
    · rw [← Real.exp_add, Real.exp_le_exp]
      have : s.ϱ ^ 2 ≤ s.D.om s.L (s.N + 2) c ξ ^ 2 := pow_le_pow_left₀ (by linarith) h.le 2
      nlinarith
    · positivity
  have h3 := h1.const_mul (Real.exp (-(lam s / 2 * s.ϱ ^ 2)))
  have h4 : Integrable (fun ξ => if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0) (stdγ ℕ) :=
    h3.mono' hm.aestronglyMeasurable (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]; exact hb ξ)
  refine ⟨h4, (integral_mono h4 h3 hb).trans ?_⟩
  rw [integral_const_mul, qϱ, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

lemma Fx_exp (c : Blk) : Integrable (fun ξ => Real.exp (Fx s c ξ)) (stdγ ℕ) ∧ Real.log (∫ ξ, Real.exp (Fx s c ξ) ∂(stdγ ℕ)) ≤ qϱ s := by
  obtain ⟨h1, h2⟩ := big_int (s := s) c
  have h3 : ∀ ξ, Real.exp (Fx s c ξ) ≤ 1 + (if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0) := fun ξ => by
    unfold Fx; split_ifs
    · linarith
    · rw [Real.exp_zero, add_zero]
  have h4 : Integrable (fun ξ => 1 + (if s.ϱ < s.D.om s.L (s.N + 2) c ξ then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c ξ ^ 2) else 0)) (stdγ ℕ) := (integrable_const (1 : ℝ)).add h1
  have h5 : Integrable (fun ξ => Real.exp (Fx s c ξ)) (stdγ ℕ) := h4.mono' (Fx_meas c).exp.aestronglyMeasurable (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, Real.abs_exp]; exact h3 ξ)
  refine ⟨h5, ?_⟩
  have h6 := integral_mono h5 h4 h3
  rw [integral_add (integrable_const _) h1, integral_const] at h6
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at h6
  have h8 : 0 < ∫ ξ, Real.exp (Fx s c ξ) ∂(stdγ ℕ) := integral_exp_pos h5
  have h9 := Real.log_le_sub_one_of_pos h8
  linarith

variable {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W)

/-- 已揭示的胞腔的个数。 -/
noncomputable def nn (b : Sm) (K : SD.Cut s) (p : Blk → Prop) : ((s.alg b).C → Yc) → ℝ := sE b K p fun _ _ => 1

include hW in
lemma nn_ν (p : Blk → Prop) : Integrable (nn b K p) (νW b W) := sE_ν hW p fun _ => integrable_const _

lemma sE_nonneg (p : Blk → Prop) {f : (s.alg b).C → Yc → ℝ} (h : ∀ c y, 0 ≤ f c y) (σ : (s.alg b).C → Yc) : 0 ≤ sE b K p f σ := Finset.sum_nonneg fun c _ => h c _

lemma sE_smul (p : Blk → Prop) (a : ℝ) (f : (s.alg b).C → Yc → ℝ) (σ : (s.alg b).C → Yc) : sE b K p (fun c y => a * f c y) σ = a * sE b K p f σ := by
  unfold sE; rw [Finset.mul_sum]

lemma sE_mono (p : Blk → Prop) {f g : (s.alg b).C → Yc → ℝ} (h : ∀ c y, f c y ≤ g c y) (σ : (s.alg b).C → Yc) : sE b K p f σ ≤ sE b K p g σ := Finset.sum_le_sum fun c _ => h c _

/-- 由非负可积函数的 Lebesgue 积分的不等式得 Bochner 积分的不等式。 -/
lemma toR {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ) : ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0), ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg0)).1 h

include hW in
/-- **大的原来的噪声由条件相对熵控制。** -/
theorem m1_bd (p : Blk → Prop) : lam s / 2 * ∫ σ, sE b K p (m1f b) σ ∂(νW b W) ≤ ∫ σ, hh b K W p σ ∂(νW b W) + qϱ s * ∫ σ, nn b K p σ ∂(νW b W) := by
  have hl := lam_pos (s := s)
  have h1 := ent_sum_p (S := St b K) hW (fun c => p c.1) (F := fun c => Fx s c.1) (fun c => Fx_meas c.1) (fun c => Fx_nonneg c.1) (m := fun _ => qϱ s) (fun c => (Fx_exp c.1).1) fun c => (Fx_exp c.1).2
  have i1 : Integrable (sE b K p fun c y => Fx s c.1 y.1) (νW b W) := by
    have e : (sE b K p fun c y => Fx s c.1 y.1) = fun σ => lam s / 2 * sE b K p (m1f b) σ := by
      funext σ
      rw [← sE_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Fx, m1f]; split_ifs <;> simp
    rw [e]; exact (sE_ν hW p m1f_int).const_mul _
  have i2 := (hh_ν (b := b) (K := K) hW p).add ((nn_ν (b := b) (K := K) hW p).const_mul (qϱ s))
  have hq := qϱ_pos (s := s)
  have m1 : Measurable fun σ => ENNReal.ofReal (sE b K p (fun c y => Fx s c.1 y.1) σ) := (sE_meas b K p fun c => (Fx_meas c.1).comp measurable_fst).ennreal_ofReal
  have m2 : Measurable fun σ => ENNReal.ofReal (hh b K W p σ + qϱ s * nn b K p σ) := ((hh_meas b K hW p).add ((sE_meas b K p fun _ => measurable_const).const_mul _)).ennreal_ofReal
  have h2 := toR (f := sE b K p fun c y => Fx s c.1 y.1) (g := fun σ => hh b K W p σ + qϱ s * nn b K p σ) i1 i2 (sE_nonneg p fun c y => Fx_nonneg _ _)
    (fun σ => add_nonneg (hh_nonneg _ _ _ _) (mul_nonneg hq.le (sE_nonneg p (fun _ _ => zero_le_one) σ))) (by
      rw [lint_ν b hW m1, lint_ν b hW m2]
      refine le_trans (le_of_eq (lintegral_congr fun σ => ?_)) (h1.trans (le_of_eq (lintegral_congr fun σ => ?_)))
      · rw [← sE_psum b K p fun c y => Fx_nonneg _ _]
      · congr 1
        rw [psum_all, hh_eq b K hW, nn, sE, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun c hc => ?_]
        · simp only [mul_one]
        · have := hc_nonneg hW (pre_spec (S := St b K) rfl (Finset.mem_filter.1 hc).1).1 σ
          positivity)
  have e1 : ∫ σ, sE b K p (fun c y => Fx s c.1 y.1) σ ∂(νW b W) = lam s / 2 * ∫ σ, sE b K p (m1f b) σ ∂(νW b W) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    show _ = lam s / 2 * sE b K p (m1f b) σ
    rw [← sE_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Fx, m1f]; split_ifs <;> simp
  rw [e1, integral_add (hh_ν hW p) ((nn_ν hW p).const_mul _), integral_const_mul] at h2
  exact h2

/-- 大的备用噪声的六阶矩。 -/
noncomputable def p2 (s : SD) : ℝ := 48 / lam s ^ 3 * qϱ s

lemma p2_pos : 0 < p2 s := by have := lam_pos (s := s); have := qϱ_pos (s := s); unfold p2; positivity

lemma f2_mom (c : (s.alg b).C) : ∫⁻ x, ENNReal.ofReal (f2 b c (0, x)) ∂(stdγ ℕ) ≤ ENNReal.ofReal (p2 s) := by
  have hl := lam_pos (s := s)
  obtain ⟨h1, h2⟩ := big_int (s := s) c.1
  have h3 := h1.const_mul (48 / lam s ^ 3)
  have h4 : ∀ x, f2 b c (0, x) ≤ 48 / lam s ^ 3 * (if s.ϱ < s.D.om s.L (s.N + 2) c.1 x then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c.1 x ^ 2) else 0) := fun x => by
    unfold f2; dsimp only
    split_ifs
    · set u := s.D.om s.L (s.N + 2) c.1 x
      have h5 := Real.pow_div_factorial_le_exp (x := lam s / 2 * u ^ 2) (by positivity) 3
      have e : (lam s / 2 * u ^ 2) ^ 3 / (Nat.factorial 3 : ℝ) = lam s ^ 3 / 48 * u ^ 6 := by
        rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]; ring
      rw [e] at h5
      calc u ^ 6 = 48 / lam s ^ 3 * (lam s ^ 3 / 48 * u ^ 6) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
    · rw [mul_zero]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (48 / lam s ^ 3 * (if s.ϱ < s.D.om s.L (s.N + 2) c.1 x then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c.1 x ^ 2) else 0)) ∂(stdγ ℕ) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h4 x)
    _ = ENNReal.ofReal (∫ x, 48 / lam s ^ 3 * (if s.ϱ < s.D.om s.L (s.N + 2) c.1 x then Real.exp (lam s / 2 * s.D.om s.L (s.N + 2) c.1 x ^ 2) else 0) ∂(stdγ ℕ)) :=
        (ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun x => mul_nonneg (by positivity) (by split_ifs <;> positivity))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity))

include hW in
/-- **备用噪声与此前的信息独立。** -/
theorem m2_bd (p : Blk → Prop) : ∫ σ, sE b K p (f2 b) σ ∂(νW b W) ≤ p2 s * ∫ σ, nn b K p σ ∂(νW b W) := by
  have hp := p2_pos (s := s)
  have mf : ∀ c : (s.alg b).C, Measurable fun x : Xc => ENNReal.ofReal (f2 b c (0, x)) := fun c =>
    (Measurable.ite (measurableSet_lt measurable_const (s.D.om_meas _ _)) ((s.D.om_meas _ _).pow_const 6) measurable_const).ennreal_ofReal
  have h1 := fresh_sum (S := St b K) hW (q := fun c x => if p c.1 then ENNReal.ofReal (f2 b c (0, x)) else 0) fun c => by
    split_ifs <;> [exact mf c; exact measurable_const]
  have m1 : Measurable fun σ => ENNReal.ofReal (sE b K p (f2 b) σ) :=
    (sE_meas b K p fun c => Measurable.ite (measurableSet_lt measurable_const (om_ms2 _)) ((om_ms2 _).pow_const 6) measurable_const).ennreal_ofReal
  have m2 : Measurable fun σ => ENNReal.ofReal (p2 s * nn b K p σ) := ((sE_meas b K p fun _ => measurable_const).const_mul _).ennreal_ofReal
  rw [← integral_const_mul]
  refine toR (sE_ν hW p (f2_int b)) ((nn_ν hW p).const_mul _) (sE_nonneg p (f2_nonneg b)) (fun σ => mul_nonneg hp.le (sE_nonneg p (fun _ _ => zero_le_one) σ)) ?_
  rw [lint_ν b hW m1, lint_ν b hW m2]
  refine le_trans (le_of_eq (lintegral_congr fun σ => ?_)) (h1.trans (lintegral_mono fun σ => ?_))
  · rw [← sE_psum b K p (f2_nonneg b)]; rfl
  · refine mul_le_mul_left ?_ _
    rw [psum_all, nn, ← sE_smul, ← sE_psum b K p fun _ _ => by simpa using hp.le, psum_all]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs
    · rw [mul_one]; exact f2_mom c
    · rw [lintegral_zero]

end

end FC

end Flow

end ConformalPhi4
