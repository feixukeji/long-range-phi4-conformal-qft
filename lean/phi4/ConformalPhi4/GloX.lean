/-
自举的一步，I：倾斜权的尾项与 `Φ`，噪声与场的指数尾。
-/
import ConformalPhi4.GloW

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma CD.om_ord (D : CD) (L : ℕ) {n n' : ℕ} (h : n ≤ n') (c : Blk) (ξ : Xc) : D.om L n c ξ ≤ D.om L n' c ξ := by
  unfold CD.om
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => mem_wds.2 ((mem_wds.1 hl).trans h)) fun l _ _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds Ds' : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r r' : ℤ} {w Λ T₄ τ : ℝ} {h : HΔ m.s} {d : ℝ} {k q : ℕ}

/-- 尾项与 `D` 无关。 -/
lemma Tls.cD (T : m.Tls J Ds 𝒲 w η r T₄ τ) : m.Tls J Ds' 𝒲 w η r T₄ τ := ⟨T.T40, T.τ0, T.hτ, T.hT4⟩

lemma Cnd.cD (C : Cnd m v J Ds η mw h d r r' k q) (hD : ∃ d₀, ∀ d ∈ Ds', d = d₀) : Cnd m v J Ds' η mw h d r r' k q :=
  ⟨C.hJ, C.sm, C.M, hD, C.hr, C.hρ, C.hR, C.hN, C.hd, C.hr'⟩

include G in
lemma Zc_eq : Zc v = Real.exp (δδ v 𝒲) * ZZ 𝒲 := by
  rw [δδ, Real.exp_log (div_pos (m.WW₀_gw v).ZZ_pos G.ZZ_pos), div_mul_cancel₀ _ G.ZZ_pos.ne']

include G in
/-- 倾斜权的尾项。 -/
lemma Tls.tw (T : m.Tls J Ds (m.WW₀ v) w η r (Real.exp (-Λ)) (Real.exp (-Λ))) (hδ : δδ v 𝒲 ≤ Λ) : m.Tls J Ds 𝒲 w η r 1 1 := by
  have hZ := G.ZZ_pos
  have h1 : ENNReal.ofReal (Real.exp (-Λ) * ZZ (m.WW₀ v)) ≤ ENNReal.ofReal (1 * ZZ 𝒲) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ZZ (m.WW₀ v) = _ from Zc_eq G, ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) hZ.le
  refine ⟨zero_le_one, zero_le_one, fun P hP h2 => ?_, ?_⟩
  · exact (lintegral_mono fun u => mul_le_mul_right (G.le u) _).trans ((T.hτ P hP h2).trans h1)
  · exact (Finset.sum_le_sum fun c _ => lintegral_mono fun u => mul_le_mul_right (G.le u) _).trans (T.hT4.trans h1)

variable (v J) in
/-- 与权无关的部分。 -/
noncomputable def Bst (d : ℝ) (k q : ℕ) : ℝ := 1 + 4 * 247 ^ 3 * J + ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) * Real.log (2 / Zc v) +
  θv v ^ k * (Real.log (2 / Zc v) + Cr (v.low J ∅)) + (1 / 2) ^ q * Real.log (2 / Zc v)

lemma l2Z : 0 ≤ Real.log (2 / Zc v) := Real.log_nonneg (by rw [le_div_iff₀ (Zc_pos v)]; linarith [Zc_le v])

lemma Bst_ge (hρ : 0 ≤ m.s.ρ₀) (hd : 0 ≤ d) : 1 ≤ Bst v J d k q := by
  have h1 := l2Z (v := v); have h2 := Cr_nonneg (v.low J ∅) (show 0 ≤ (m.lo J ∅).ρ₀ from hρ); have h3 := (θv_pos v).le; have := m.s.L0
  have p1 : 0 ≤ ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) * Real.log (2 / Zc v) := by positivity
  have p2 : 0 ≤ θv v ^ k * (Real.log (2 / Zc v) + Cr (v.low J ∅)) := by positivity
  have p3 : 0 ≤ (1 / 2 : ℝ) ^ q * Real.log (2 / Zc v) := by positivity
  have p4 : (0 : ℝ) ≤ 4 * 247 ^ 3 * J := by positivity
  unfold Bst; linarith

include G in
/-- `Φ` 的界。 -/
lemma Φ_tw (hρ : 0 ≤ m.s.ρ₀) (hd : 0 ≤ d) (hs : (m.s.L : ℝ) ^ J ≤ d) : Φb v J Ds 𝒲 1 1 d k q ≤ 5 * (Bst v J d k q + δδ v 𝒲 ^ 2) := by
  have hZ := G.ZZ_pos; have hZ0 := Zc_pos v
  have hδ := G.δ_nonneg
  have hL := m.s.L0
  have h2 := Cr_nonneg (v.low J ∅) (show 0 ≤ (m.lo J ∅).ρ₀ from hρ); have h3 := (θv_pos v).le
  have hd1 : 0 < d := lt_of_lt_of_le (by positivity) hs
  have h4 : ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hd1).2 hs) (by norm_num)
  have h40 : 0 ≤ ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) := by positivity
  have h5 : θv v ^ k ≤ 1 := pow_le_one₀ h3 (θv_lt v).le
  have h50 : 0 ≤ θv v ^ k := by positivity
  have h6 : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h60 : 0 ≤ (1 / 2 : ℝ) ^ q := by positivity
  have e1 : Real.log (2 / ZZ 𝒲) = Real.log (2 / Zc v) + δδ v 𝒲 := by
    rw [δδ, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have e2 : Real.log (1 / ZZ 𝒲) ≤ Real.log (2 / Zc v) + δδ v 𝒲 := by
    rw [← e1]; exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hZ.le)
  have h7 := l2Z (v := v)
  have e3 : Cr (v.low J Ds) = Cr (v.low J ∅) := rfl
  have h8 := Dt_lo (m := m) (J := J) (Ds := Ds)
  unfold Φb Bst
  rw [e1, e3]
  set a := ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ); set b := θv v ^ k; set c := (1 / 2 : ℝ) ^ q
  set ℓ := Real.log (2 / Zc v); set δ := δδ v 𝒲
  have k1 : a * (ℓ + δ) ≤ a * ℓ + δ := by have := mul_le_mul_of_nonneg_right h4 hδ; linarith
  have k2 : b * (Real.log (1 / ZZ 𝒲) + Cr (v.low J ∅)) ≤ b * (ℓ + Cr (v.low J ∅)) + δ := by
    have p1 := mul_le_mul_of_nonneg_right h5 hδ
    have p2 := mul_le_mul_of_nonneg_left e2 h50
    linarith
  have k3 : c * (ℓ + δ) ≤ c * ℓ + δ := by have := mul_le_mul_of_nonneg_right h6 hδ; linarith
  have k4 : 0 ≤ a * ℓ := by positivity
  have k5 : 0 ≤ b * (ℓ + Cr (v.low J ∅)) := by positivity
  have k6 : 0 ≤ c * ℓ := by positivity
  have k7 : 3 * δ ≤ 2 + 2 * δ ^ 2 := by nlinarith [sq_nonneg (δ - 1)]
  have k8 : (0 : ℝ) ≤ 4 * 247 ^ 3 * J := by positivity
  have k9 : 0 ≤ δ ^ 2 := sq_nonneg _
  linarith

/-! ### 观测量 -/

lemma Ob_om (n : ℕ) (c : m.C) : m.Ob fun u => m.s.D.om m.s.L n c.1 (u.1 c).1 where
  meas := om_msn n c
  nn u := m.s.D.om_nonneg _ _ _
  fst u u' h1 _ := by rw [h1 c]

lemma bJ_fst (u u' : m.Om) (h1 : ∀ c, (u.1 c).1 = (u'.1 c).1) (h2 : u.2 = u'.2) : m.bJ J u = m.bJ J u' := by
  unfold bJ; simp only [h1, h2]

lemma Ob_bn (n : ℕ) {t : ℝ} (ht : 0 < t) (z : E3) : m.Ob fun u => bn m.s.D.Δ n t z (m.bJ J u) where
  meas := (bn_meas _ _ _ _).comp (m.bJ_meas J)
  nn u := bn_nonneg ht.le _ _
  fst u u' h1 h2 := by rw [bJ_fst u u' h1 h2]

variable (v mw) in
/-- 尾部的常数。 -/
noncomputable def Ks (h : HΔ m.s) : ℝ := 5 * (k6' v mw h (m.s.N + 5) + k7' v mw h) + 1

lemma Ks_pos (h : HΔ m.s) : 0 < Ks v mw h := by
  have := k6_nonneg (v := v) (mw := mw) h (m.s.N + 5); have := k7_nonneg (v := v) (mw := mw) h
  unfold Ks; linarith

variable (v mw) in
/-- 指数尾。 -/
noncomputable def Ee (h : HΔ m.s) (Λ T : ℝ) : ℝ := max (Real.exp (-Λ)) (Real.exp (-(T / (2 * √(Ks v mw h)))))

lemma Ee_anti (h : HΔ m.s) {T T' : ℝ} (hT : T ≤ T') : Ee v mw h Λ T' ≤ Ee v mw h Λ T := by
  have := Ks_pos (v := v) (mw := mw) h
  exact max_le_max le_rfl (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hT (by positivity))))

lemma Ee_pos (h : HΔ m.s) {T : ℝ} : 0 < Ee v mw h Λ T := lt_max_of_lt_left (Real.exp_pos _)

lemma Cnd.dL (C : Cnd m v J Ds η mw h d r r' k q) : (m.s.L : ℝ) ^ J ≤ d := by
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have := m.s.L0
  exact (le_mul_of_one_le_left (by positivity) hC1).trans C.hd

/-- **噪声的指数尾。** -/
theorem tail_om (T0 : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r (Real.exp (-Λ)) (Real.exp (-Λ))) (C : Cnd m v J ∅ η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    (c : m.C) (hc : c.1.lev ≤ J) (hcr : ∀ i, |ctr m.s.L c.1 i| + (r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw : ℕ) ≤ r') {T : ℝ} (hT : 0 ≤ T) (hB : 4 * Ks v mw h * Bst v J d k q ≤ T ^ 2) :
    pA v {u | T < m.s.D.om m.s.L (m.s.N + 5) c.1 (u.1 c).1} ≤ Ee v mw h Λ T := by
  have hk6 := k6_nonneg (v := v) (mw := mw) h (m.s.N + 5); have hk7 := k7_nonneg (v := v) (mw := mw) h
  refine tail (Ob_om (m.s.N + 5) c) (Ks_pos h) hT hB fun 𝒲 G hδ => ?_
  set D1 : Finset Pos := {fun i => ctr m.s.L c.1 i} with hD1
  have T1 : m.Tls J D1 𝒲 (ww m J mw) η r 1 1 := (T0.cD (Ds' := D1)).tw G hδ
  have C1 : Cnd m v J D1 η mw h d r r' k q := C.cD ⟨_, fun d hd => Finset.mem_singleton.1 hd⟩
  refine (omn_bd G (m.s.N + 5) T1 C1 hRg c hc (Finset.mem_singleton_self _) hcr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ G.ZZ_pos.le))
  have h1 := Φ_tw (Ds := D1) G C.hρ C.d0 C.dL (k := k) (q := q)
  have h2 := Bst_ge (v := v) (J := J) (k := k) (q := q) C.hρ C.d0
  have h3 : 0 ≤ δδ v 𝒲 ^ 2 := sq_nonneg _
  calc _ ≤ k6' v mw h (m.s.N + 5) * (5 * (Bst v J d k q + δδ v 𝒲 ^ 2)) := mul_le_mul_of_nonneg_left h1 hk6
    _ = (5 * k6' v mw h (m.s.N + 5)) * (Bst v J d k q + δδ v 𝒲 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold Ks; linarith) (by linarith)

/-- **场的指数尾。** -/
theorem tail_b (T0 : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r (Real.exp (-Λ)) (Real.exp (-Λ))) (C : Cnd m v J ∅ η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    {t : ℝ} (ht : 0 < t) (htJ : t ≤ (m.s.L : ℝ) ^ J) {z : E3} {r'' : ℤ} (hz : ∀ i, |z i| ≤ r'') (hr'' : r'' + mar m J mw k d ≤ r') {T : ℝ} (hT : 0 ≤ T) (hB : 4 * Ks v mw h * Bst v J d k q ≤ T ^ 2) :
    pA v {u | T < bn m.s.D.Δ (m.s.N + 2) t z (m.bJ J u)} ≤ Ee v mw h Λ T := by
  have hk6 := k6_nonneg (v := v) (mw := mw) h (m.s.N + 5); have hk7 := k7_nonneg (v := v) (mw := mw) h
  refine tail (Ob_bn (J := J) (m.s.N + 2) ht z) (Ks_pos h) hT hB fun 𝒲 G hδ => ?_
  refine (bs_bd G (T0.tw G hδ) C hRg ht htJ hz hr'').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ G.ZZ_pos.le))
  have h1 := Φ_tw (Ds := ∅) G C.hρ C.d0 C.dL (k := k) (q := q)
  have h2 := Bst_ge (v := v) (J := J) (k := k) (q := q) C.hρ C.d0
  have h3 : 0 ≤ δδ v 𝒲 ^ 2 := sq_nonneg _
  calc _ ≤ k7' v mw h * (5 * (Bst v J d k q + δδ v 𝒲 ^ 2)) := mul_le_mul_of_nonneg_left h1 hk7
    _ = (5 * k7' v mw h) * (Bst v J d k q + δδ v 𝒲 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold Ks; linarith) (by linarith)

end

end Md

end FC

end Flow

end ConformalPhi4
