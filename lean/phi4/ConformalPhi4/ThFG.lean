/-
定理 F：[1] 的截断测度的加权一阶矩对红外截断一致有界。
-/
import ConformalPhi4.MomW
import ConformalPhi4.LinkFar
import ConformalPhi4.Tight2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas

variable {s : SD} {v : VB s} {ρ : Mollifier R3} {ℓ : ℝ} {a : ℝ} (ha : 0 < a)

/-- 裸耦合与流的初值对应（单位尺度 `aℓ`）。 -/
structure Bare (v : VB s) (ρ : Mollifier R3) (ℓ : ℝ) {a : ℝ} (ha : 0 < a) (g m : ℝ) : Prop where
  hg : v.gk 0 = g * (a * ℓ) ^ (3 - 4 * s.D.Δ)
  hμ : v.μk 0 = m * (a * ℓ) ^ (3 - 2 * s.D.Δ)
  hc : v.ck 0 = (a * ℓ) ^ (2 * s.D.Δ) * ρ.wickConst s.D.Δ ha

variable {g m : ℝ}

lemma Bare.act (Ba : Bare v ρ ℓ ha g m) (hℓ : 0 < ℓ) (χ : IRCutoff R3) {b : ℝ} (hb : 0 < b) (φ : Field R3) :
    action s.D.Δ ρ χ ha b g m φ = ∫ y : E3, thb χ.toFun (b / (a * ℓ)) y * qf (v.gk 0) (v.μk 0) (v.ck 0) (Xm ha s.D ρ ℓ φ y) := by
  rw [action_unit ha hℓ χ hb, Ba.hg, Ba.hμ, Ba.hc]

lemma Bare.gpos (Ba : Bare v ρ ℓ ha g m) (hℓ : 0 < ℓ) : 0 < g := by
  have h1 := (v.good 0).lo
  have h2 := v.g0
  have h3 : 0 < (a * ℓ) ^ (3 - 4 * s.D.Δ) := Real.rpow_pos_of_pos (by positivity) _
  rw [Ba.hg] at h1
  by_contra h
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h3.le
  linarith

/-- 作用量的下界。 -/
lemma act_lo {χ : R3 → ℝ} {δ DD Mx : ℝ} (H : Prof χ δ DD Mx) {β : ℝ} (hβ : 0 < β) {M : ℕ} (hM : β * DD ≤ M) {X : E3 → ℝ} (hX : Continuous X) :
    -(Mx * (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀) * (2 * (M : ℝ)) ^ 3) ≤ ∫ y : E3, thb χ β y * qf (v.gk 0) (v.μk 0) (v.ck 0) (X y) := by
  have hA := A0_nonneg v
  have hg0 := v.g0
  have hMx : 0 ≤ Mx := (H.nn 0).trans (H.bd 0)
  set C := v.A₀ ^ 2 / (2 * v.g₀) + v.A₀ with hC
  have hC0 : 0 ≤ C := by positivity
  have hs : ∀ y : E3, (M : ℝ) < ‖y‖ → thb χ β y = 0 := fun y hy => H.thb_zero hβ (hM.trans_lt hy)
  have hc : Continuous fun y => thb χ β y * qf (v.gk 0) (v.μk 0) (v.ck 0) (X y) := (H.thb_cont β).mul ((qf_cont _ _ _).comp hX)
  have e1 : ∫ y : E3, thb χ β y * qf (v.gk 0) (v.μk 0) (v.ck 0) (X y) = ∫ y in Metric.closedBall (0 : E3) M, thb χ β y * qf (v.gk 0) (v.μk 0) (v.ck 0) (X y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hs y (by rwa [mem_closedBall_zero_iff, not_le] at hy), zero_mul]).symm
  have e2 : ∫ _y in Metric.closedBall (0 : E3) M, -(Mx * C) = -(Mx * C * (2 * (M : ℝ)) ^ 3) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_pi_closedBall _ (Nat.cast_nonneg M), ENNReal.toReal_ofReal (by positivity)]
    simp; ring
  rw [e1, ← e2]
  refine setIntegral_mono_on ?_ (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) Metric.isClosed_closedBall.measurableSet fun y _ => ?_
  · exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have h1 := mul_le_mul_of_nonneg_left (qf_lo hg0 (v.good 0) (X y)) (H.nn (β⁻¹ • WithLp.toLp 2 y))
  have h2 := mul_le_mul_of_nonneg_right (H.bd (β⁻¹ • WithLp.toLp 2 y)) hC0
  show _ ≤ χ (β⁻¹ • WithLp.toLp 2 y) * _
  rw [mul_neg] at h1; linarith

/-- **单位尺度的场的加权一阶矩对红外截断一致有界。** -/
theorem cut_mom (h : HΔ s) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (hN : 2 ≤ s.N) (I : InsD v)
    (hρ : RhoOf s.D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (s.D.g : E3 → ℝ)) (hn : s.D.Nrm) (Ba : Bare v ρ ℓ ha g m) (χ : IRCutoff R3) :
    ∃ b₀ Bt : ℝ, ∀ b, 0 < b → b₀ ≤ b → ∀ μ : Measure (Field R3), IsFractionalGaussian s.D.Δ μ →
      ∫⁻ φ, (∫⁻ y, ENNReal.ofReal (|Xm ha s.D ρ ℓ φ y| * ww7 y)) ∂(μ.tilted fun φ => -action s.D.Δ ρ χ ha b g m φ) ≤ ENNReal.ofReal Bt := by
  obtain ⟨δ, DD, Mx, H⟩ := prof_of χ
  obtain ⟨cM, cu, β₀, c₁, hcu, hβ₀, hc₁, hreg⟩ := ex_region H v
  obtain ⟨X₀, B, hB, hE⟩ := fam_e4 h S M hN I cM hcu
  have ht : 0 < a * ℓ := by positivity
  have hA := A0_nonneg v
  have hg0 := v.g0
  have hMx : 0 ≤ Mx := (H.nn 0).trans (H.bd 0)
  have hc4 := Md.c4g_pos s
  set C := Mx * (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀) with hC
  have hC0 : 0 ≤ C := by positivity
  -- 粗界的常数
  set Λ₁ := C * (2 * |cM|) ^ 3 + (3 * |cM|) ^ 3 * (cu + cu * (1 + Md.c4g s)) with hΛ₁
  have hΛ₁0 : 0 ≤ Λ₁ := by positivity
  by_cases hμe : ∃ μ : Measure (Field R3), IsFractionalGaussian s.D.Δ μ
  swap
  · exact ⟨0, 0, fun b _ _ μ hμ => absurd ⟨μ, hμ⟩ hμe⟩
  set CX := 2 * Real.exp (((a * ℓ) ^ s.D.Δ) ^ 2 * covForm s.D.Δ (r0 ρ ha) / 2) with hCX
  have hCX0 : 0 ≤ CX := by positivity
  refine ⟨(a * ℓ) * max β₀ (X₀ / c₁), (∫ y, ww7 y) + 4 ^ (7 : ℝ) * B * (∫ y, ww7 y) + (Λ₁ * 32 ^ 3 + CX) * ∫ y : E3, (1 + ‖y‖) ^ (-(4 : ℝ)), fun b hb hbb μ hμ => ?_⟩
  have := hμ.1
  set β := b / (a * ℓ) with hβd
  have hβ : 0 < β := by positivity
  have hβb : max β₀ (X₀ / c₁) ≤ β := by rw [hβd, le_div_iff₀ ht]; linarith
  obtain ⟨G, w, hGB, hJ, hc₁β, hDD, hV⟩ := hreg β ((le_max_left _ _).trans hβb)
  have hX₀ : X₀ ≤ G.ρ₀ := by
    have h1 : X₀ / c₁ ≤ β := (le_max_right _ _).trans hβb
    rw [div_le_iff₀ hc₁] at h1; linarith
  -- 作用量
  set A := action s.D.Δ ρ χ ha b g m with hAd
  have hAm : Measurable A := action_meas ρ ha χ s.D.Δ b g m
  have hAi : Integrable (fun φ => Real.exp (-A φ)) μ := CutMeas.exp_int ρ ha χ hb s.D.Δ (Ba.gpos ha hℓ) m
  have hAe : ∀ φ, A φ = ∫ y, thb χ.toFun β y * qf (v.gk 0) (v.μk 0) (v.ck 0) (Xm ha s.D ρ ℓ φ y) := fun φ => Ba.act ha hℓ χ hb φ
  have hprob : IsProbabilityMeasure (μ.tilted fun φ => -A φ) := isProbabilityMeasure_tilted hAi
  have hs : ∀ y : E3, (G.M : ℝ) < ‖y‖ → thb χ.toFun β y = 0 := fun y hy => H.thb_zero hβ (hDD.trans_lt hy)
  have hMR : (G.M : ℝ) < G.Rg := by linarith [hGB.hR]
  -- 半径
  have hρ1 : (1 : ℤ) ≤ G.ρ₀ := hGB.ρ1
  set n₀ : ℕ := (G.ρ₀ / 16).toNat with hn₀
  have n1 : (n₀ : ℤ) = G.ρ₀ / 16 := Int.toNat_of_nonneg (by omega)
  have n2 : 16 * (n₀ : ℤ) ≤ G.ρ₀ := by omega
  have n3 : G.ρ₀ ≤ 16 * (n₀ : ℤ) + 16 := by omega
  have n2' : 16 * (n₀ : ℝ) ≤ G.ρ₀ := by exact_mod_cast n2
  have n3' : (G.ρ₀ : ℝ) ≤ 16 * (n₀ : ℝ) + 16 := by exact_mod_cast n3
  have hρM : (G.ρ₀ : ℝ) ≤ G.M := by exact_mod_cast G.hM
  have hρ1' : (1 : ℝ) ≤ G.ρ₀ := by exact_mod_cast hρ1
  -- 近处
  have near : ∫⁻ φ, ENNReal.ofReal (∫ y, eta ((n₀ : ℝ) - 1) y * (ww7 y * Xm ha s.D ρ ℓ φ y ^ 4)) ∂(μ.tilted fun φ => -A φ) ≤ ENNReal.ofReal (4 ^ (7 : ℝ) * B * ∫ y, ww7 y) := by
    have hF : Continuous (Function.uncurry fun (y : E3) (t : ℝ) => eta ((n₀ : ℝ) - 1) y * (ww7 y * t ^ 4)) := ((eta_cont _).comp continuous_fst).mul ((ww7_cont.comp continuous_fst).mul (continuous_snd.pow 4))
    have h1 := link_lin (m := G.md) (v := w.vb) (θ := thb χ.toFun β) ha rfl hρ hℓ hr hn hμ hMR (H.thb_cont β) hs hV hAm hAi hAe hF (isCompact_closedBall (0 : E3) n₀)
      (fun y hy t => by rw [mem_closedBall_zero_iff, not_le] at hy; show eta _ y * _ = 0; rw [eta_zero (by linarith), zero_mul])
      (fun y hy => by
        rw [mem_closedBall_zero_iff] at hy
        have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
        show ‖y‖ < G.Rg; linarith) ENNReal.measurable_ofReal
    refine h1.le.trans ?_
    exact near_sum (n₀ := n₀) hB (fun p hp => hE G w hGB hJ hX₀ p fun i => by have := hp i; omega) (by linarith)
  -- 远处
  set Λ := Λ₁ * (G.ρ₀ : ℝ) ^ 3 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hZ₀ := Md.Zc_pos w.vb
  have hMc : (G.M : ℝ) ≤ |cM| * G.ρ₀ := by
    have h1 : ((G.M : ℝ) + 1) ≤ G.Mc := by exact_mod_cast G.hMc
    have h2 := hGB.hMc
    have h3 : cM * G.ρ₀ ≤ |cM| * G.ρ₀ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  have hZ : Md.Zc w.vb ≤ ∫ φ, Real.exp (-A φ) ∂μ := link_Z (m := G.md) (v := w.vb) (θ := thb χ.toFun β) ha rfl hρ hℓ hr hn hμ hMR (H.thb_cont β) hs hV hAm hAi hAe
  have hΛA : ∀ φ, Real.exp (-A φ) ≤ Real.exp Λ * Md.Zc w.vb := fun φ => by
    have h1 := act_lo (v := v) H hβ hDD (Xm_cont ha (D := s.D) (ρ := ρ) (ℓ := ℓ) φ)
    rw [← hAe] at h1
    have h2 := hGB.Z_lo hcu
    have h3 : Real.log (2 / Md.Zc w.vb) = Real.log 2 - Real.log (Md.Zc w.vb) := Real.log_div (by norm_num) hZ₀.ne'
    have h4 : (2 * (G.M : ℝ)) ^ 3 ≤ (2 * |cM|) ^ 3 * (G.ρ₀ : ℝ) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h5 : (3 * cM) ^ 3 ≤ (3 * |cM|) ^ 3 := pow_le_pow_left₀ (by
      have : 0 ≤ cM := by
        by_contra hh
        have h6 := hGB.hMc
        have : cM * (G.ρ₀ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hh).le (by linarith)
        have h7 : ((G.M : ℝ) + 1) ≤ G.Mc := by exact_mod_cast G.hMc
        linarith [(Nat.cast_nonneg G.M : (0 : ℝ) ≤ G.M)]
      positivity) (by linarith [le_abs_self cM]) 3
    have h6 : (3 * cM) ^ 3 * (G.ρ₀ : ℝ) ^ 3 * (cu + cu * (1 + Md.c4g s)) ≤ (3 * |cM|) ^ 3 * (G.ρ₀ : ℝ) ^ 3 * (cu + cu * (1 + Md.c4g s)) := by gcongr
    have h7 : -A φ ≤ Λ + Real.log (Md.Zc w.vb) := by
      have h8 := mul_le_mul_of_nonneg_left h4 hC0
      rw [hΛ, hΛ₁]; nlinarith
    calc Real.exp (-A φ) ≤ Real.exp (Λ + Real.log (Md.Zc w.vb)) := Real.exp_le_exp.2 h7
      _ = _ := by rw [Real.exp_add, Real.exp_log hZ₀]
  have far : ∀ y, ∫⁻ φ, ENNReal.ofReal |Xm ha s.D ρ ℓ φ y| ∂(μ.tilted fun φ => -A φ) ≤ ENNReal.ofReal (Λ + CX) := fun y => by
    refine (ent_abs hAm hAi (Xm_meas ha y) hΛ0 hZ₀ hZ hΛA).trans ?_
    rw [ENNReal.ofReal_add hΛ0 hCX0]
    exact add_le_add le_rfl (Xm_exp ha hμ y)
  refine mom_bound (Xm_joint ha) (Xm_cont ha) (R := (n₀ : ℝ) - 1) (mul_nonneg (by positivity) (integral_nonneg fun y => (ww7_pos y).le)) (by positivity) near far fun y hy => ?_
  have p1 : (G.ρ₀ : ℝ) ≤ 32 * (1 + ‖y‖) := by linarith [norm_nonneg y]
  have p2 : (G.ρ₀ : ℝ) ^ 3 ≤ 32 ^ 3 * (1 + ‖y‖) ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) p1 3
  have p3 : (1 : ℝ) ≤ (1 + ‖y‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg y])
  have p4 : (1 + ‖y‖) ^ (3 : ℝ) = (1 + ‖y‖) ^ 3 := by exact_mod_cast Real.rpow_natCast (1 + ‖y‖) 3
  have p5 : Λ ≤ Λ₁ * 32 ^ 3 * (1 + ‖y‖) ^ 3 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p2 hΛ₁0
  rw [p4, add_mul]
  exact add_le_add p5 (le_mul_of_one_le_right hCX0 p3)

end FC

end Flow

end ConformalPhi4
