/-
自举的一步，II：由 `J` 处的尾得到 `J' ≤ J` 处的尾项。
-/
import ConformalPhi4.GloX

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

variable {m : Md} {v : VB m.s} {J J' : ℕ} {η : ℝ} {mw : ℕ} {r r' : ℤ} {Λ : ℝ} {h : HΔ m.s} {d : ℝ} {k q : ℕ}

/-! ### Gauss 尾 -/

variable (v) in
/-- 噪声的 Gauss 尾。 -/
lemma gau_om (n : ℕ) (c : m.C) (T : ℝ) (hT : 0 ≤ T) : pA v {u | T < m.s.D.om m.s.L n c.1 (u.1 c).1} ≤ 2 * nw n / Zc v * Real.exp (-(m.s.D.lam0 m.s.L n * T ^ 2)) := by
  have hZ := Zc_pos v
  have hl := m.s.D.lam0_pos m.s.odd.pos n
  have hn := nw_pos n
  set l := m.s.D.lam0 m.s.L n
  have hA : MeasurableSet {u : m.Om | T < m.s.D.om m.s.L n c.1 (u.1 c).1} := measurableSet_lt measurable_const (om_msn n c)
  have h1 : ∫⁻ u in {u : m.Om | T < m.s.D.om m.s.L n c.1 (u.1 c).1}, m.WW₀ v u ∂m.P ≤ ENNReal.ofReal (Real.exp (-(l * T ^ 2))) * ENNReal.ofReal (2 * nw n) := by
    have h2 : ∀ u ∈ {u : m.Om | T < m.s.D.om m.s.L n c.1 (u.1 c).1}, m.WW₀ v u ≤ ENNReal.ofReal (Real.exp (-(l * T ^ 2))) * ENNReal.ofReal (Real.exp (l * m.s.D.om m.s.L n c.1 (u.1 c).1 ^ 2)) := fun u hu => by
      have hu' : T < m.s.D.om m.s.L n c.1 (u.1 c).1 := hu
      refine (m.WW₀_le v u).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hu'.le 2) hl.le
      linarith
    refine (setLIntegral_mono' hA h2).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    have hm : Measurable fun ξ : Xc => ENNReal.ofReal (Real.exp (l * m.s.D.om m.s.L n c.1 ξ ^ 2)) := (((m.s.D.om_meas _ c.1).pow_const 2).const_mul _).exp.ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have h3 : MeasurePreserving (fun u : m.Om => (u.1 c).1) m.P (stdγ ℕ) :=
      measurePreserving_fst.comp ((measurePreserving_eval (fun _ : m.C => γY) c).comp measurePreserving_fst)
    rw [h3.lintegral_comp hm]
    exact m.s.D.om_exp (L3 m.s) n c.1
  rw [pA_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hZ]; linarith

/-- 场的 Gauss 尾的常数。 -/
noncomputable def Cbg (h : HΔ m.s) : ℝ := c0 m.s * (36 * Cdec m.s h (m.s.N + 5))

lemma Cbg_pos (h : HΔ m.s) : 0 < Cbg h := by
  have := c0_pos m.s; have := (Cdec_spec m.s h (m.s.N + 5)).1; unfold Cbg; positivity

variable (v) in
/-- 场的 Gauss 尾。 -/
lemma gau_b (hJ : J ≤ m.s.J) (h : HΔ m.s) {P : Blk} (hP : ∀ i, |ctr m.s.L P i| ≤ r) (hr : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) (T : ℝ) (hT : 0 ≤ T) :
    pA v {u | T < (m.lo J ∅).bQ (m.bJ J u) P} ≤ 2 / Zc v * Real.exp (-((2 * Cbg h)⁻¹ * T ^ 2)) := by
  have h1 := tail_g (v := v) (Ob_bn (J := J) (m.s.N + 2) (t := (m.s.L : ℝ) ^ J) (by have := m.s.L0; positivity) (ct m.s.L P)) (Cbg_pos h) hT fun 𝒲 G => by
    refine (S_crude (Ds := ∅) G hJ h hP hr).trans (le_of_eq ?_)
    congr 1; unfold Cbg; ring
  refine h1.trans (le_of_eq ?_)
  congr 3; ring

/-! ### 四次矩 -/

variable (v) in
/-- 场的四次矩的尾。 -/
lemma four_b (hJ : J ≤ m.s.J) (h : HΔ m.s) {P : Blk} (hP : ∀ i, |ctr m.s.L P i| ≤ r) (hr : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) {M T p E : ℝ} (hM : 0 ≤ M) (hT : T ^ 2 ≤ ((m.s.L : ℝ) ^ J) ^ 7)
    (hp : pA v {u | T < (m.lo J ∅).bQ (m.bJ J u) P} ≤ p)
    (hE : M ^ 4 * p + 2 * Cg6 (inv_pos.2 (mul_pos two_pos (Cbg_pos h))) * (2 / Zc v) * Real.exp (-((2 * Cbg h)⁻¹ * M ^ 2 / 2)) ≤ E) :
    ∫⁻ u, (if ((m.s.L : ℝ) ^ J) ^ 7 < (m.lo J ∅).bQ (m.bJ J u) P ^ 2 then ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J ∅).bQ (m.bJ J u) P ^ 4) else 0) * m.WW₀ v u ∂m.P ≤ ENNReal.ofReal (E * ZZ (m.WW₀ v)) := by
  have hZ := Zc_pos v
  have hL1 := m.s.L1; have hL0 := m.s.L0
  have hO : m.Ob fun u => (m.lo J ∅).bQ (m.bJ J u) P := Ob_bn (J := J) (m.s.N + 2) (t := (m.s.L : ℝ) ^ J) (by positivity) (ct m.s.L P)
  have hA : MeasurableSet {u | T < (m.lo J ∅).bQ (m.bJ J u) P} := measurableSet_lt measurable_const hO.meas
  have h1 := four_t (v := v) hO (inv_pos.2 (mul_pos two_pos (Cbg_pos h))) (by positivity : 0 ≤ 2 / Zc v) (fun T hT => gau_b v hJ h hP hr T hT) hM T
  have ht7 : 1 ≤ ((m.s.L : ℝ) ^ J) ^ 7 := one_le_pow₀ (one_le_pow₀ hL1.le)
  refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hZ.le)))
  · rw [← lintegral_indicator hA]
    refine lintegral_mono fun u => ?_
    split_ifs with h2
    · have h3 : T < (m.lo J ∅).bQ (m.bJ J u) P := by
        have h4 : T ^ 2 < (m.lo J ∅).bQ (m.bJ J u) P ^ 2 := hT.trans_lt h2
        exact lt_of_pow_lt_pow_left₀ 2 (hO.nn u) h4
      rw [indicator_of_mem (show u ∈ {u | T < (m.lo J ∅).bQ (m.bJ J u) P} from h3)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_of_le_one_left (by have := hO.nn u; positivity) (inv_le_one_of_one_le₀ ht7)
    · rw [zero_mul]; exact bot_le
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl) hE

variable (v) in
/-- 噪声的四次矩的尾。 -/
lemma four_om (c : m.C) (hmw : 1 ≤ mw) (hη : 0 ≤ η) {M T p E : ℝ} (hM : 0 ≤ M) (hT : T ^ 2 ≤ η * ww m J mw ^ 4)
    (hp : pA v {u | T < m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1} ≤ p)
    (hE : M ^ 4 * p + 2 * Cg6 (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)) * (2 * nw (m.s.N + 2) / Zc v) * Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * M ^ 2 / 2)) ≤ E) :
    ∫⁻ u, ENNReal.ofReal (F4 m.s (ww m J mw) η c.1 (u.1 c)) * m.WW₀ v u ∂m.P ≤ ENNReal.ofReal (E * ZZ (m.WW₀ v)) := by
  have hZ := Zc_pos v
  have hL1 := m.s.L1; have hL0 := m.s.L0
  have hO : m.Ob fun u => m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1 := Ob_om (m.s.N + 2) c
  have hA : MeasurableSet {u : m.Om | T < m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1} := measurableSet_lt measurable_const hO.meas
  have hn := nw_pos (m.s.N + 2)
  have h1 := four_t (v := v) hO (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)) (by positivity : 0 ≤ 2 * nw (m.s.N + 2) / Zc v) (fun T hT => gau_om v (m.s.N + 2) c T hT) hM T
  have hw1 : 1 ≤ ww m J mw := by
    have h2 : (1 : ℝ) ≤ mw := by exact_mod_cast hmw
    unfold ww; exact one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ hL1.le)
  have h3l : 1 ≤ (m.s.L : ℝ) ^ (3 * c.1.lev) := one_le_pow₀ hL1.le
  refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hZ.le)))
  · rw [← lintegral_indicator hA]
    refine lintegral_mono fun u => ?_
    unfold F4
    split_ifs with h2
    · have h3 : T < m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1 := by
        have h5 : η * ww m J mw ^ 4 ≤ η * ww m J mw ^ 4 * (m.s.L : ℝ) ^ (3 * c.1.lev) := le_mul_of_one_le_right (by positivity) h3l
        have h4 : T ^ 2 < m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1 ^ 2 := (hT.trans h5).trans_lt h2
        exact lt_of_pow_lt_pow_left₀ 2 (hO.nn u) h4
      rw [indicator_of_mem (show u ∈ {u : m.Om | T < m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1} from h3)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h6 : (ww m J mw)⁻¹ ^ 4 * ((m.s.L : ℝ) ^ (3 * c.1.lev))⁻¹ ≤ 1 := mul_le_one₀ (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw1)) (by positivity) (inv_le_one_of_one_le₀ h3l)
      exact mul_le_of_le_one_left (by positivity) h6
    · rw [ENNReal.ofReal_zero, zero_mul]; exact bot_le
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl) hE

end

end Md

end FC

end Flow

end ConformalPhi4
