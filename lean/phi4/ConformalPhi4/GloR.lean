/-
推论 15.13 的最终形式：`b_P`、`V`、`ω_c` 的二阶矩都 `≤ C Φ`。
-/
import ConformalPhi4.GloQ

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r r' : ℤ} {S S₄ T₄ τ : ℝ}

variable (v mw) in
/-- `V` 的常数。 -/
noncomputable def k4' (h : HΔ m.s) : ℝ := k1' v mw + Kv v mw * (2 * k3' v mw h + 1)

variable (v mw) in
/-- `ω_c` 的常数。 -/
noncomputable def k5' (h : HΔ m.s) : ℝ := (m.s.ϱ ^ 2 + 2 / lam m.s * (1 + qϱ m.s * ((m.s.L : ℝ) ^ 6 + (4 * (m.s.L : ℝ) + 1) ^ 3))) * (k4' v mw h + 1)

lemma k4_nonneg (h : HΔ m.s) : 0 ≤ k4' v mw h := by
  have := k1_nonneg (v := v) (mw := mw); have := k3_nonneg (v := v) (mw := mw) h; have := Kv_nonneg v mw
  unfold k4'; positivity

lemma k5_nonneg (h : HΔ m.s) : 0 ≤ k5' v mw h := by
  have := k4_nonneg (v := v) (mw := mw) h; have := lam_pos (s := m.s); have := qϱ_pos (s := m.s); have := m.s.L0
  unfold k5'; positivity

include G in
lemma Φ_ge1 (T40 : 0 ≤ T₄) (τ0 : 0 ≤ τ) (hρ : 0 ≤ m.s.ρ₀) {d : ℝ} (hd : 0 ≤ d) (k q : ℕ) : 1 ≤ Φb v J Ds 𝒲 T₄ τ d k q := by
  obtain ⟨p1, p2, p3, p4⟩ := Φ_parts (v := v) (J := J) (Ds := Ds) G T40 τ0 hρ hd k q
  have hJ0 : 0 ≤ Dt (m.lo J Ds) := Dt_nonneg
  have hδ2 : 0 ≤ δδ v 𝒲 ^ 2 := sq_nonneg _
  unfold Φb; linarith

/-- 条件的总和。 -/
structure Cnd (m : Md) (v : VB m.s) (J : ℕ) (Ds : Finset Pos) (η : ℝ) (mw : ℕ) (h : HΔ m.s) (d : ℝ) (r r' : ℤ) (k q : ℕ) : Prop where
  hJ : J ≤ m.s.J
  sm : SM v
  M : SMw v η mw
  hD : ∃ d₀, ∀ d ∈ Ds, d = d₀
  hr : 2 * (r + 1) ≤ m.s.ρ₀
  hρ : 0 ≤ m.s.ρ₀
  hR : (m.s.M : ℝ) + 1 ≤ m.Rg
  hN : 2 ≤ m.s.N
  hd : Cdec m.s h (m.s.N + 5) * (m.s.L : ℝ) ^ J ≤ d
  hr' : r' + q * mar m J mw k d ≤ r

variable {h : HΔ m.s} {d : ℝ} {k q : ℕ}

lemma Cnd.d0 (C : Cnd m v J Ds η mw h d r r' k q) : 0 ≤ d := by
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  exact le_trans (by have := m.s.L0; positivity) C.hd

lemma Cnd.rr (C : Cnd m v J Ds η mw h d r r' k q) : r' ≤ r := by
  have h1 := mar_nonneg (m := m) (J := J) (mw := mw) (k := k) C.d0
  have h2 := C.hr'
  have : 0 ≤ (q : ℤ) * mar m J mw k d := by positivity
  linarith

include G in
/-- **最粗的场的二阶矩。** -/
theorem b_bd (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (C : Cnd m v J Ds η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) :
    ∀ P ∈ (m.lo J Ds).Cs, (∀ i, |ctr m.s.L P i| ≤ r') → ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (k3' v mw h * Φb v J Ds 𝒲 T₄ τ d k q * ZZ 𝒲) := by
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have hZ := G.ZZ_pos
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ G.ZZ_pos]; linarith [G.ZZ_le])
  have hc := c0_pos m.s
  intro P hP h1
  have h2 := S_iter G T C.hJ (C.sm.low J C.hD) (C.M.low J Ds) C.hr C.hρ C.hR h C.hN k C.hd (S := c0 m.s * (36 * Cdec m.s h (m.s.N + 5) * Real.log (2 / ZZ 𝒲))) (by positivity)
    (fun P _ hP => S_crude G C.hJ h hP hRg) q P hP fun i => by have := h1 i; have := C.hr'; linarith
  refine h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hZ.le))
  obtain ⟨p1, p2, p3, p4⟩ := Φ_parts (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  have h3 := (E0_Φ (v := v) (mw := mw) G T.T40 T.τ0 C.hρ h C.d0 (J := J) (Ds := Ds) k q).2
  have h4 : (1 / 2 : ℝ) ^ q * Real.log (2 / ZZ 𝒲) ≤ Φb v J Ds 𝒲 T₄ τ d k q := by
    have hJ0 : 0 ≤ Dt (m.lo J Ds) := Dt_nonneg
    have hδ2 : 0 ≤ δδ v 𝒲 ^ 2 := sq_nonneg _
    have := T.T40; have := T.τ0
    unfold Φb; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c0 m.s * (36 * Cdec m.s h (m.s.N + 5)))
  unfold k3'
  linarith

include G in
/-- 归纳中的全部量。 -/
theorem hy_bd (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (C : Cnd m v J Ds η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) :
    m.Hy J Ds 𝒲 (ww m J mw) η r' (k3' v mw h * Φb v J Ds 𝒲 T₄ τ d k q) (k3' v mw h * Φb v J Ds 𝒲 T₄ τ d k q + τ) T₄ ∧
      VBd v J Ds 𝒲 mw (k3' v mw h * Φb v J Ds 𝒲 T₄ τ d k q) (k3' v mw h * Φb v J Ds 𝒲 T₄ τ d k q + τ) T₄ k ≤ k4' v mw h * Φb v J Ds 𝒲 T₄ τ d k q := by
  have hΦ1 := Φ_ge1 (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  refine ⟨(T.mono C.rr).hy G (mul_nonneg (k3_nonneg h) (by linarith)) (b_bd G T C hRg), ?_⟩
  have h3 := (E0_Φ (v := v) (mw := mw) G T.T40 T.τ0 C.hρ h C.d0 (J := J) (Ds := Ds) k q).1
  obtain ⟨p1, p2, p3, p4⟩ := Φ_parts (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  have h4 : τ ≤ Φb v J Ds 𝒲 T₄ τ d k q := by
    have hJ0 : 0 ≤ Dt (m.lo J Ds) := Dt_nonneg
    have hδ2 : 0 ≤ δδ v 𝒲 ^ 2 := sq_nonneg _
    have := T.T40
    unfold Φb; linarith
  have hK := Kv_nonneg v mw
  rw [VBd_lin, low_Kv]
  unfold k4'
  set Φ := Φb v J Ds 𝒲 T₄ τ d k q
  have h5 : Kv v mw * (k3' v mw h * Φ + (k3' v mw h * Φ + τ)) ≤ Kv v mw * ((2 * k3' v mw h + 1) * Φ) := mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

/-- 胞腔的噪声的平方乘权。 -/
noncomputable def omF (𝒲 : m.Om → ℝ≥0∞) (c : m.C) (u : m.Om) : ℝ≥0∞ := ENNReal.ofReal (m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1 ^ 2) * 𝒲 u

include G in
lemma omF_meas (c : m.C) : Measurable (omF 𝒲 c) := (((om_ms1 (s := m.s) c.1).comp ((measurable_pi_apply c).comp measurable_fst)).pow_const 2).ennreal_ofReal.mul G.meas

include G in
/-- 固定外层噪声时 `ω_c²` 的积分。 -/
lemma omF_one (hJ : J ≤ m.s.J) (u : m.Om) (c : m.Cq J Ds) (hD : cpos (m.lo J Ds) c.1 ∈ Ds) :
    ∫⁻ σ, omF 𝒲 (up1 hJ c) (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) ≤
      ENNReal.ofReal (Cω (m.lo J Ds) * (Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (cpos (m.lo J Ds) c.1) (r1 (m.lo J Ds)) + zu J Ds 𝒲 u)) := by
  have hW := G.wt (J := J) (Ds := Ds) u
  obtain ⟨hf, h1⟩ := om2_fix (s := m.lo J Ds) (v := v.low J Ds) hW hD c rfl
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  symm
  refine (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun σ => sq_nonneg _)).trans ?_
  have hm : Measurable fun σ : ((m.lo J Ds).alg (m.bJ J u)).C → Yc => ENNReal.ofReal ((m.lo J Ds).D.om (m.lo J Ds).L ((m.lo J Ds).N + 2) c.1 (σ c).1 ^ 2) :=
    (((om_ms1 (s := m.lo J Ds) c.1).comp (measurable_pi_apply c)).pow_const 2).ennreal_ofReal
  refine (lint_ν _ hW hm).trans (lintegral_congr fun σ => ?_)
  exact congrArg (fun y : Yc => ENNReal.ofReal (m.s.D.om m.s.L (m.s.N + 2) c.1 y.1 ^ 2) * 𝒲 (m.mrg J Ds σ u)) (mrg_up hJ c σ u).symm

include G in
/-- **`ω_c` 的二阶矩**，`D` 为 `c` 的中心。 -/
theorem om_bd2 (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (C : Cnd m v J Ds η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    (c : m.C) (hc : c.1.lev ≤ J) (hD : (fun i => ctr m.s.L c.1 i) ∈ Ds) (hcr : ∀ i, |ctr m.s.L c.1 i| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) ≤ r') :
    ∫⁻ u, omF 𝒲 c u ∂m.P ≤ ENNReal.ofReal (k5' v mw h * Φb v J Ds 𝒲 T₄ τ d k q * ZZ 𝒲) := by
  obtain ⟨H, hV⟩ := hy_bd G T C hRg
  have hJ := C.hJ
  have hΦ1 := Φ_ge1 (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  set Φ := Φb v J Ds 𝒲 T₄ τ d k q with hΦ
  have hZ := G.ZZ_pos
  have hCω := Cω_nonneg (s := m.lo J Ds)
  set c' : m.Cq J Ds := ⟨c.1, (m.lo_iff c.2).2 hc⟩ with hc'
  have hup : up1 hJ c' = c := rfl
  have hrr := C.rr; have hr := C.hr
  have hout : ∀ i, 2 * (|cpos (m.lo J Ds) c.1 i| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) + 1) ≤ m.s.ρ₀ := fun i => by
    have := hcr i; show 2 * (|ctr m.s.L c.1 i| + _ + 1) ≤ _; linarith
  have h1 : ∀ u, ∫⁻ σ, omF 𝒲 (up1 hJ c') (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) ≤
      ENNReal.ofReal (Cω (m.lo J Ds)) * (RV v J Ds 𝒲 η mw k (cpos (m.lo J Ds) c.1) u + ENNReal.ofReal (zu J Ds 𝒲 u)) := fun u => by
    refine (omF_one (v := v) G hJ u c' hD).trans ?_
    rw [ENNReal.ofReal_mul hCω]
    refine mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)) _
    exact RV_ge G hJ (C.sm.low J C.hD) (C.M.low J Ds) k hout u
  rw [← hup, m.lint (Ds := Ds) hJ (omF_meas G (up1 hJ c'))]
  refine (lintegral_mono h1).trans ?_
  have hm := RV_meas (v := v) G H hJ k (z := cpos (m.lo J Ds) c.1) hcr
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm, G.int_z hJ]
  have h2 := int_RV G H hJ C.hρ k (z := cpos (m.lo J Ds) c.1) hcr
  refine (mul_le_mul_right (add_le_add (h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hV hZ.le))) le_rfl) _).trans ?_
  have hk4 := k4_nonneg (v := v) (mw := mw) h
  have hΦ0 : 0 ≤ Φ := by linarith
  rw [← ENNReal.ofReal_add (by positivity) hZ.le, ← ENNReal.ofReal_mul hCω]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [low_Cω] at hCω ⊢
  unfold k5'
  have h3 : k4' v mw h * Φ * ZZ 𝒲 + ZZ 𝒲 ≤ (k4' v mw h + 1) * Φ * ZZ 𝒲 := by nlinarith
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h3 hCω
    _ = _ := by ring

end

end Md

end FC

end Flow

end ConformalPhi4
