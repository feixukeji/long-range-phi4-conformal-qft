/-
自举的一步，III：尾项的传递与初始的尾项。
-/
import ConformalPhi4.GloY
import ConformalPhi4.GloY1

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

variable {m : Md} {v : VB m.s} {J J' : ℕ} {η : ℝ} {mw : ℕ} {r r' r'' : ℤ} {Λ Λ' : ℝ} {h : HΔ m.s} {d : ℝ} {k q : ℕ}

variable (v) in
/-- 场的 Gauss 余项。 -/
noncomputable def Gb (h : HΔ m.s) (M : ℝ) : ℝ := 2 * Cg6 (inv_pos.2 (mul_pos two_pos (Cbg_pos h))) * (2 / Zc v) * Real.exp (-((2 * Cbg h)⁻¹ * M ^ 2 / 2))

variable (v) in
/-- 噪声的 Gauss 余项。 -/
noncomputable def Gω (M : ℝ) : ℝ := 2 * Cg6 (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)) * (2 * nw (m.s.N + 2) / Zc v) * Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * M ^ 2 / 2))

/-- 由概率的界得到尾项。 -/
theorem tls_of (hJ : J ≤ m.s.J) (hmw : 1 ≤ mw) (hη : 0 ≤ η) (h : HΔ m.s) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) {M Tb Tω pb pω E : ℝ} (hM : 0 ≤ M) (hTb : 0 ≤ Tb) (hTω : 0 ≤ Tω) (hE : 0 ≤ E)
    (h1 : Tb ^ 2 ≤ ((m.s.L : ℝ) ^ J) ^ 7) (h2 : Tω ^ 2 ≤ η * ww m J mw ^ 4)
    (hb : ∀ P ∈ (m.lo J ∅).Cs, (∀ i, |ctr m.s.L P i| ≤ r) → pA v {u | Tb < (m.lo J ∅).bQ (m.bJ J u) P} ≤ pb)
    (hω : ∀ c : m.C, c.1.lev ≤ J → (∀ i, |ctr m.s.L c.1 i| ≤ r) → pA v {u | Tω < m.s.D.om m.s.L (m.s.N + 2) c.1 (u.1 c).1} ≤ pω)
    (e1 : M ^ 4 * pb + Gb v h M ≤ E) (hpω : 0 ≤ M ^ 4 * pω + Gω v M) (e2 : m.s.Cl.card * (M ^ 4 * pω + Gω v M) ≤ E) : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r E E where
  T40 := hE
  τ0 := hE
  hτ P hP h3 := four_b v hJ h h3 hRg hM h1 (hb P hP h3) e1
  hT4 := by
    have hZ := Zc_pos v
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((M ^ 4 * pω + Gω v M) * ZZ (m.WW₀ v))) fun c hc => ?_).trans ?_
    · obtain ⟨a1, a2⟩ := (Finset.mem_filter.1 hc).2
      exact four_om v c hmw hη hM h2 (hω c a1 a2) le_rfl
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right ?_ hpω) e2) hZ.le
      have h3 : (Finset.univ.filter (fun c : m.C => c.1.lev ≤ J ∧ ∀ k, |ctr m.s.L c.1 k| ≤ r)).card ≤ m.s.Cl.card :=
        (Finset.card_filter_le _ _).trans (le_of_eq (by rw [Finset.card_univ, Fintype.card_coe]))
      exact_mod_cast h3

/-- **初始的尾项。** -/
theorem tls0 (hJ : J ≤ m.s.J) (hmw : 1 ≤ mw) (hη : 0 ≤ η) (h : HΔ m.s) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) {M T E : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (h1 : T ^ 2 ≤ ((m.s.L : ℝ) ^ J) ^ 7) (h2 : T ^ 2 ≤ η * ww m J mw ^ 4)
    (e1 : M ^ 4 * (2 / Zc v * Real.exp (-((2 * Cbg h)⁻¹ * T ^ 2))) + Gb v h M ≤ E)
    (e2 : m.s.Cl.card * (M ^ 4 * (2 * nw (m.s.N + 2) / Zc v * Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * T ^ 2))) + Gω v M) ≤ E) : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r E E := by
  have hZ := Zc_pos v; have hn := nw_pos (m.s.N + 2)
  have hC : 0 < Cg6 (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)) := Cg6_pos _
  exact tls_of hJ hmw hη h hRg hM hT hT hE h1 h2 (fun P _ hP => gau_b v hJ h hP hRg T hT) (fun c _ _ => gau_om v _ c T hT) e1 (by unfold Gω; positivity) e2

/-- **尾项的传递。** -/
theorem tls_step (T0 : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r (Real.exp (-Λ)) (Real.exp (-Λ))) (C : Cnd m v J ∅ η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    (hJ' : J' ≤ J) (hr'' : r'' + (m.s.L : ℤ) ^ (J + 1) + mar m J mw k d ≤ r') {M T E : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hB : 4 * Ks v mw h * Bst v J d k q ≤ T ^ 2)
    (h1 : ((1 + √(c0 m.s) * nb m J) * T) ^ 2 ≤ ((m.s.L : ℝ) ^ J') ^ 7) (h2 : T ^ 2 ≤ η * ww m J' mw ^ 4)
    (e1 : M ^ 4 * ((nb m J + 1) * Ee v mw h Λ T) + Gb v h M ≤ E)
    (e2 : m.s.Cl.card * (M ^ 4 * Ee v mw h Λ T + Gω v M) ≤ E) : m.Tls J' ∅ (m.WW₀ v) (ww m J' mw) η r'' E E := by
  have hZ := Zc_pos v; have hn := nw_pos (m.s.N + 2); have hnb := nb_nonneg (m := m) (J := J)
  have hC : 0 < Cg6 (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)) := Cg6_pos _
  have hL1 := m.s.L1; have hL0 := m.s.L0
  have hD : 1 ≤ 1 + √(c0 m.s) * nb m J := by have := mul_nonneg (Real.sqrt_nonneg (c0 m.s)) hnb; linarith
  have hmar := mar_nonneg (m := m) (J := J) (mw := mw) (k := k) C.d0
  have hLJ : (0 : ℤ) ≤ (m.s.L : ℤ) ^ (J + 1) := by positivity
  have hRg' : (r'' : ℝ) + 2 * (m.s.L : ℝ) ^ J' < m.Rg := by
    have a1 : r'' ≤ r := by have := C.rr; omega
    have a2 : (r'' : ℝ) ≤ r := by exact_mod_cast a1
    have a3 : (m.s.L : ℝ) ^ J' ≤ (m.s.L : ℝ) ^ J := pow_le_pow_right₀ hL1.le hJ'
    linarith
  refine tls_of (hJ'.trans C.hJ) C.M.m1 C.M.η0.le h hRg' (Tb := (1 + √(c0 m.s) * nb m J) * T) hM (by positivity) hT hE h1 h2 (fun P hP hPr => ?_) (fun c hc hcr => ?_) e1
    (by have := (Ee_pos (v := v) (mw := mw) (Λ := Λ) h (T := T)).le; unfold Gω; positivity) e2
  · have a1 : (1 + √(c0 m.s) * nb m J) * T / (1 + √(c0 m.s) * nb m J) = T := by field_simp
    have a2 := tail_low T0 C hRg hJ' (z := fun i => ctr m.s.L P i) hPr hr'' (T := (1 + √(c0 m.s) * nb m J) * T) (by positivity) (by rw [a1]; exact hB)
    rw [a1] at a2
    exact a2
  · refine (pA_mono v fun u hu => ?_).trans (tail_om T0 C hRg c (hc.trans hJ') (fun i => ?_) hT hB)
    · exact lt_of_lt_of_le (show T < _ from hu) (m.s.D.om_ord m.s.L (by omega) c.1 _)
    · have b2 := hcr i
      have b5 : (r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw : ℕ) ≤ mar m J mw k d := by
        have e : r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw = 2 * m.s.L ^ (J + 1) + k * ((140 + Cn m.s * mw) * m.s.L ^ (J + 1)) := rfl
        rw [e]; unfold mar
        have : 0 ≤ ⌈d⌉ := Int.ceil_nonneg C.d0
        have : (0 : ℤ) ≤ 5 * (m.s.L : ℤ) ^ J := by positivity
        linarith
      linarith

lemma δ0 : δδ v (m.WW₀ v) = 0 := by unfold δδ; rw [div_self (Zc_pos v).ne', Real.log_one]

lemma Dt0 : Dt (m.lo J ∅) = 0 := by unfold Dt; exact if_pos rfl

/-- **能量的期望**（`D = ∅`，没有倾斜）。 -/
theorem V_bd (T0 : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r (Real.exp (-Λ)) (Real.exp (-Λ))) (hΛ : 0 ≤ Λ) (C : Cnd m v J ∅ η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    {z : Pos} (hz : ∀ i, |z i| + mar m J mw k d ≤ r') :
    ∫⁻ u, ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) z (r1 (m.lo J ∅))) ∂m.P ≤
      ENNReal.ofReal (k4' v mw h * (3 + ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) * Real.log (2 / Zc v) + θv v ^ k * (Real.log (2 / Zc v) + Cr (v.low J ∅)) + (1 / 2) ^ q * Real.log (2 / Zc v)) * Zc v) := by
  have G := m.WW₀_gw v
  obtain ⟨H, hV⟩ := hy_bd G T0 C hRg
  have hZ := Zc_pos v
  have b5 : (r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw : ℕ) ≤ mar m J mw k d := by
    have e : r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw = 2 * m.s.L ^ (J + 1) + k * ((140 + Cn m.s * mw) * m.s.L ^ (J + 1)) := rfl
    rw [e]; unfold mar
    have : 0 ≤ ⌈d⌉ := Int.ceil_nonneg C.d0
    have : (0 : ℤ) ≤ 5 * (m.s.L : ℤ) ^ J := by positivity
    linarith
  have hz' : ∀ i, |z i| + (r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw : ℕ) ≤ r' := fun i => by have := hz i; linarith
  have hrr := C.rr; have hr := C.hr
  refine (lintegral_mono fun u => RV_ge G C.hJ (C.sm.low J C.hD) (C.M.low J ∅) k (fun i => by have := hz' i; linarith) u).trans ?_
  refine (int_RV G H C.hJ C.hρ k hz').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hV.trans (mul_le_mul_of_nonneg_left ?_ (k4_nonneg h))) hZ.le))
  have h1 : Real.exp (-Λ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.log (1 / Zc v) ≤ Real.log (2 / Zc v) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hZ.le)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (Cr (v.low J ∅)))) (pow_nonneg (θv_pos v).le k)
  unfold Φb
  rw [δ0, Dt0]
  linarith

end

end Md

end FC

end Flow

end ConformalPhi4
