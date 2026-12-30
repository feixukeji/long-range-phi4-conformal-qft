/-
单位块上能量的期望的一致界（近处）。
-/
import ConformalPhi4.InsEn2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma e4_meas (p : Pos) : Measurable (e4 p) := by
  have h : Measurable fun q : Sm × E3 => (q.1 : E3 → ℝ) q.2 ^ 4 := joint_meas.pow_const 4
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cb ⟨0, p⟩))).measurable

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm}

/-- 能量与权之积有界。 -/
lemma e4_Gu {p : Pos} (hp : ∀ k, 2 * |p k| ≤ s.ρ₀) : ∃ Bo : ℝ, ∀ φ, |e4 p φ * v.Gu φ| ≤ Bo := by
  have hg := v.g0
  have hA := A0_nonneg v
  set x : Blk := ⟨0, p⟩ with hx
  set S := s.Bx.image (Blk.mk 0) with hS
  have hxS : x ∈ S := by
    refine Finset.mem_image.2 ⟨p, Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 ?_), rfl⟩
    have := hp k; have := s.hM; have := abs_nonneg (p k); omega
  set C := v.A₀ ^ 2 / (2 * v.g₀) + v.A₀ with hC
  refine ⟨2 / v.g₀ * Real.exp C * ∏ _y ∈ S.erase x, Real.exp v.cV, fun φ => ?_⟩
  have h0 := e4_nonneg p φ
  rw [abs_of_nonneg (mul_nonneg h0 (v.Gu_pos φ).le), VB.Gu, ← Finset.mul_prod_erase S _ hxS, ← mul_assoc]
  have h1 : ∏ y ∈ S.erase x, Real.exp (-v.V0 y φ) ≤ ∏ _y ∈ S.erase x, Real.exp v.cV :=
    Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun y _ => Real.exp_le_exp.2 (by linarith [v.V0lo y φ])
  have h2 : v.g₀ / 2 * e4 p φ - C ≤ v.V0 x φ := by
    rw [v.V00 x rfl hp, v.Veq]
    have h3 := V_lo (P := v.P) s.odd v.g0 (v.good x.lev) x φ
    have h4 : en v.P.dφ s.L φ x = e4 p φ := by
      rw [← cb_en s.odd]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h : (fsp v.P s.L s.odd).evj 0 y φ = (φ : E3 → ℝ) y := by
        show (s.L : ℝ) ^ (((0 : ℕ) : ℝ) * v.P.dφ) * (φ : E3 → ℝ) ((s.L : ℝ) ^ 0 • y) = _
        simp
      show (fsp v.P s.L s.odd).evj 0 y φ ^ 4 = _
      rw [h]
    rw [h4] at h3; exact h3
  set Y := e4 p φ
  have h3 : Y * Real.exp (-v.V0 x φ) ≤ 2 / v.g₀ * Real.exp C := by
    have h5 : Real.exp (-v.V0 x φ) ≤ Real.exp C * Real.exp (-(v.g₀ / 2 * Y)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h6 : Y * Real.exp (-(v.g₀ / 2 * Y)) ≤ 2 / v.g₀ := by
      have h6 := Real.add_one_le_exp (v.g₀ / 2 * Y)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h7 : Y ≤ 2 / v.g₀ * (v.g₀ / 2 * Y + 1) := by
        have : 2 / v.g₀ * (v.g₀ / 2 * Y + 1) = Y + 2 / v.g₀ := by field_simp
        rw [this]; have : 0 < 2 / v.g₀ := by positivity
        linarith
      exact h7.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    calc _ ≤ Y * (Real.exp C * Real.exp (-(v.g₀ / 2 * Y))) := mul_le_mul_of_nonneg_left h5 h0
      _ = Real.exp C * (Y * Real.exp (-(v.g₀ / 2 * Y))) := by ring
      _ ≤ Real.exp C * (2 / v.g₀) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = _ := by ring
  exact mul_le_mul h3 h1 (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

variable (b) in
/-- 好的事件。 -/
noncomputable def indG (p : Pos) (E : Finset (s.alg b).C) (σ : (s.alg b).C → Yc) : ℝ≥0∞ := if (up (L := s.L))^[1] ⟨0, p⟩ ∈ act ((s.alg b).Ω E σ) 1 then 1 else 0

lemma indG_meas (p : Pos) (E : Finset (s.alg b).C) : Measurable (indG b p E) := by
  have h := indE_meas (b := b) p 1 E
  have e : indG b p E = fun σ => 1 - indE b p 1 E σ := by
    funext σ; unfold indG indE; split_ifs <;> simp
  rw [e]; exact h.const_sub 1

lemma indG_dep (p : Pos) (E : Finset (s.alg b).C) {σ τ : (s.alg b).C → Yc} (h : ∀ c ∈ E, σ c = τ c) : indG b p E σ = indG b p E τ := by
  unfold indG Alg.Ω; rw [bad_dep h]

lemma tow_G (S : Strat (s.alg b).C) (p : Pos) {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Measurable W) :
    ∫⁻ σ, indG b p (Ef S σ) σ * (∫⋯∫⁻_(Ef S σ)ᶜ, W ∂fun _ => γY) σ ∂(Measure.pi fun _ => γY) = ∫⁻ σ, indG b p (Ef S σ) σ * W σ ∂(Measure.pi fun _ => γY) := by
  have h1 := tower (S := S) (G := fun A σ => indG b p A σ * W σ) (fun A => (indG_meas p A).mul hW) (Fintype.card (s.alg b).C) ∅
  refine Eq.trans (lintegral_congr fun σ => ?_) h1.symm
  show indG b p (Ef S σ) σ * (∫⋯∫⁻_(Ef S σ)ᶜ, W ∂fun _ => γY) σ = (∫⋯∫⁻_(Ef S σ)ᶜ, (fun τ => indG b p (Ef S σ) τ * W τ) ∂fun _ => γY) σ
  have hi : indG b p (Ef S σ) σ ≠ ⊤ := by unfold indG; split_ifs <;> simp
  rw [lmarginal, lmarginal, ← lintegral_const_mul' _ _ hi]
  refine lintegral_congr fun y => ?_
  rw [indG_dep p (Ef S σ) (σ := Function.updateFinset σ (Ef S σ)ᶜ y) (τ := σ) fun c hc => by
    rw [Function.updateFinset, dif_neg (by simpa using hc)]]

/-- 好的情形的条件期望。 -/
lemma cond_e4 (S : SM v) (hJ : 1 ≤ s.J) {p : Pos} (hpr : ∀ k, 2 * |p k| ≤ s.ρ₀) {c C θ : ℝ} (I : InsP v (e4 p) {⟨0, p⟩} c C θ) (σ : (s.alg b).C → Yc) :
    indG b p (Ef (St b (KF s)) σ) σ * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, WO v b (e4 p) ∂fun _ => γY) σ ≤ ENNReal.ofReal (c + C * θ) * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, v.W0 b ∂fun _ => γY) σ := by
  have hS : (St b (KF s)).nxt = (s.alg b).nxt := rfl
  set E := Ef (St b (KF s)) σ with hE
  have hc := I.c0; have hC := I.C0; have hθ := I.θ0
  unfold indG
  split_ifs with hg
  swap
  · rw [zero_mul]; exact bot_le
  rw [one_mul]
  have hlev : Levels s.L (Ωf (St b (KF s)) σ) := lev_Ω E σ
  have h5 : par s.L p ∈ Ωf (St b (KF s)) σ 1 := (mem_act.1 hg).2
  have hsub : ({⟨0, p⟩} : Finset Blk) ⊆ mg s.L (Ωf (St b (KF s)) σ) 0 := by
    rw [Finset.singleton_subset_iff]
    refine mem_mg.2 ⟨rfl, ?_, h5⟩
    refine hlev.nest 0 _ h5 p fun i => ?_
    have a3 := par_bound s.odd (p i)
    have a4 : par s.L p i = (p i + (s.L : ℤ) / 2) / s.L := rfl
    rw [← a4] at a3
    have := abs_nonneg (p i - s.L * par s.L p i)
    have : (180 : ℤ) ≤ s.L := by exact_mod_cast s.large
    linarith
  have hD : v.B.Dom {⟨0, p⟩} (Ωf (St b (KF s)) σ) v.V0 := ⟨hlev, v.V0n, fun x hx => by
    obtain ⟨h1, _, h3⟩ := mem_mg.1 hx
    exact v.V00 x h1 fun k => VB.child_Q b (S := St b (KF s)) (σ := σ) (i := 0) h3 k, hsub⟩
  obtain ⟨z1, z2⟩ := I.main _ _ hD s.J 1 hJ hJ ⟨⟨0, p⟩, Finset.mem_singleton_self _, hg⟩ _ (reg_Phi b (KF_H S) hS (σ := σ))
  obtain ⟨Bo, hBo⟩ := e4_Gu (v := v) hpr
  set Φ := (SD.cpt (KF s) b).Phi (St b (KF s)) σ with hΦ
  set Z := v.B.Zi (Ωf (St b (KF s)) σ) v.V0 s.J Φ
  set ZO := v.B.ZO (Ωf (St b (KF s)) σ) v.V0 (e4 p) s.J Φ
  have e1 : (∫⋯∫⁻_Eᶜ, v.W0 b ∂fun _ => γY) σ = ENNReal.ofReal (v.κc * Z) := v.Zm_val b hS σ σ
  have e2 : (∫⋯∫⁻_Eᶜ, WO v b (e4 p) ∂fun _ => γY) σ = ENNReal.ofReal (v.κc * ZO) := ZO_val' v b hS σ (e4_meas p) (e4_nonneg p) hBo
  have hk := v.κ0
  rw [pow_one] at z2
  obtain ⟨z3, z4⟩ := abs_le.1 z2
  have z5 : ZO ≤ (c + C * θ) * Z := by rw [← div_le_iff₀ z1]; linarith
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc v.κc * ZO ≤ v.κc * ((c + C * θ) * Z) := mul_le_mul_of_nonneg_left z5 hk.le
    _ = _ := by ring

/-- **固定最粗的场，能量的期望。** -/
theorem fix_e4 (S : SM v) (hJ : 1 ≤ s.J) {p : Pos} {ρ : ℕ} (hout : ∀ k, 2 * (|p k| + ρ + 1) ≤ s.ρ₀) {c C θ : ℝ} (I : InsP v (e4 p) {⟨0, p⟩} c C θ) :
    ∫⁻ σ, WO v b (e4 p) σ ∂(μC (s := s) b) ≤ ENNReal.ofReal (c + C * θ) * ∫⁻ σ, v.W0 b σ ∂(μC (s := s) b) + ENNReal.ofReal (2 / v.g₀ * Vq v b (v.W0 b) p ρ) := by
  have hg := v.g0
  have hW := v.W0_wt b
  have hWO := WO_meas (v := v) (b := b) (e4_meas p)
  have hpr : ∀ k, 2 * |p k| ≤ s.ρ₀ := fun k => by have := hout k; have : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _; linarith
  have hpM : ∀ k, |p k| ≤ s.M := fun k => by have := hpr k; have := s.hM; have := abs_nonneg (p k); omega
  have t2 := tower (S := St b (KF s)) (G := fun _ => v.W0 b) (fun _ => hW.meas) (Fintype.card (s.alg b).C) ∅
  have mG : Measurable fun σ => indG b p (Ef (St b (KF s)) σ) σ := Reveal.fin_meas (S := St b (KF s)) (f := fun E σ => indG b p E σ) (fun E => indG_meas p E) (Fintype.card (s.alg b).C) ∅
  have h1 : ∀ σ, WO v b (e4 p) σ ≤ indG b p (Ef (St b (KF s)) σ) σ * WO v b (e4 p) σ + ENNReal.ofReal (ee b (K0 s) (InR s.L p ρ) σ) * v.W0 b σ := fun σ => by
    unfold indG
    split_ifs with h
    · rw [one_mul]; exact le_self_add
    · rw [zero_mul, zero_add]
      have h2 : e4 p (Tot b σ) ≤ ee b (K0 s) (InR s.L p ρ) σ := bad_e4 (b := b) hpM σ (by rw [Om_K (K' := KF s)]; exact h)
      have h3 : WO v b (e4 p) σ = ENNReal.ofReal (e4 p (Tot b σ)) * v.W0 b σ := by
        unfold WO VB.W0 Tot
        rw [← ENNReal.ofReal_mul (e4_nonneg _ _)]; congr 1; ring
      rw [h3]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
  calc _ ≤ ∫⁻ σ, (indG b p (Ef (St b (KF s)) σ) σ * WO v b (e4 p) σ + ENNReal.ofReal (ee b (K0 s) (InR s.L p ρ) σ) * v.W0 b σ) ∂(μC (s := s) b) := lintegral_mono h1
    _ = ∫⁻ σ, indG b p (Ef (St b (KF s)) σ) σ * WO v b (e4 p) σ ∂(μC (s := s) b) + ∫⁻ σ, ENNReal.ofReal (ee b (K0 s) (InR s.L p ρ) σ) * v.W0 b σ ∂(μC (s := s) b) := lintegral_add_left (mG.mul hWO) _
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [← tow_G _ p hWO, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (lintegral_mono fun σ => cond_e4 S hJ hpr I σ).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (le_of_eq t2.symm) _
        · have hi := ee_i (b := b) (W := v.W0 b) hW (fun _ => le_rfl) S hout (K0 s)
          rw [← lint_ν b hW (ee_meas b (K0 s) _).ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun σ => ee_nonneg _ _ _ _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Vq_eq]
          have a1 := aE_nonneg (b := b) (W := v.W0 b) (z := p) (ρ := ρ)
          have a2 : 0 ≤ xE b (v.W0 b) p ρ := integral_nonneg fun _ => Nat.cast_nonneg _
          show eE b (v.W0 b) p ρ ≤ _
          have : 2 / v.g₀ * (v.g₀ / 2 * eE b (v.W0 b) p ρ) = eE b (v.W0 b) p ρ := by field_simp
          have a3 : 0 ≤ 2 / v.g₀ * (aE b (v.W0 b) p ρ + xE b (v.W0 b) p ρ) := by positivity
          nlinarith

end

end FC

end Flow

end ConformalPhi4
