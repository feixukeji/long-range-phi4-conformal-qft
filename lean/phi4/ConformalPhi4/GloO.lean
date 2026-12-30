/-
推论 15.13：迭代。最粗的场的二阶矩 `≤ 2^{-q} S₀ + 2 E₀`。
-/
import ConformalPhi4.GloN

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

variable (v J Ds) in
/-- `V` 的系数。 -/
noncomputable def PB (h : HΔ m.s) : ℝ := 3 * Mc' m.s h (m.s.N + 5) ^ 2 * (Bκ (v.low J Ds) (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) * (36 * I4 * ((m.s.L : ℝ) ^ 6 + 2 / v.g₀)))

lemma PB_nonneg (h : HΔ m.s) : 0 ≤ PB v J Ds h := by
  have hI := I4_nonneg; have hL := m.s.L0; have hg0 := v.g0
  unfold PB Bκ; positivity

lemma PTd_lin (h : HΔ m.s) (d κ V : ℝ) : PTd v J Ds 𝒲 h (m.s.N + 5) d κ V = PTd v J Ds 𝒲 h (m.s.N + 5) d κ 0 + κ * PB v J Ds h * V := by
  unfold PTd NBd PB; ring

lemma VBd_lin (k : ℕ) : VBd v J Ds 𝒲 mw S S₄ T₄ k = VBd v J Ds 𝒲 mw 0 0 T₄ k + Kv (v.low J Ds) mw * (S + S₄) := by
  unfold VBd; ring

variable (v J Ds mw) in
/-- 小系数的选取。 -/
noncomputable def κs (h : HΔ m.s) : ℝ := (4 * (c0 m.s * PB v J Ds h * Kv (v.low J Ds) mw + 1))⁻¹

lemma κs_pos (h : HΔ m.s) : 0 < κs v J Ds mw h := by
  have := PB_nonneg (v := v) (J := J) (Ds := Ds) h; have := Kv_nonneg (v.low J Ds) mw; have := c0_pos m.s
  unfold κs; positivity

lemma κs_le (h : HΔ m.s) : c0 m.s * PB v J Ds h * Kv (v.low J Ds) mw * κs v J Ds mw h ≤ 1 / 4 := by
  have h1 := PB_nonneg (v := v) (J := J) (Ds := Ds) h; have h2 := Kv_nonneg (v.low J Ds) mw; have h3 := c0_pos m.s
  set x := c0 m.s * PB v J Ds h * Kv (v.low J Ds) mw with hx
  have hx0 : 0 ≤ x := by positivity
  unfold κs
  rw [← hx, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

variable (v J Ds 𝒲 mw T₄ τ) in
/-- 递推的余项。 -/
noncomputable def E0 (h : HΔ m.s) (d : ℝ) (k : ℕ) : ℝ := τ / 4 + c0 m.s * PTd v J Ds 𝒲 h (m.s.N + 5) d (κs v J Ds mw h) (VBd v J Ds 𝒲 mw 0 0 T₄ k)

variable (m J Ds) in
/-- 尾项。 -/
structure Tls (𝒲 : m.Om → ℝ≥0∞) (w η : ℝ) (r : ℤ) (T₄ τ : ℝ) : Prop where
  T40 : 0 ≤ T₄
  τ0 : 0 ≤ τ
  hτ : ∀ P ∈ (m.lo J Ds).Cs, (∀ k, |ctr m.s.L P k| ≤ r) → ∫⁻ u, (if ((m.s.L : ℝ) ^ J) ^ 7 < (m.lo J Ds).bQ (m.bJ J u) P ^ 2 then ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) else 0) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (τ * ZZ 𝒲)
  hT4 : ∑ c ∈ Finset.univ.filter (fun c : m.C => c.1.lev ≤ J ∧ ∀ k, |ctr m.s.L c.1 k| ≤ r), ∫⁻ u, ENNReal.ofReal (F4 m.s w η c.1 (u.1 c)) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (T₄ * ZZ 𝒲)

lemma Tls.mono {w : ℝ} (T : m.Tls J Ds 𝒲 w η r T₄ τ) (h : r' ≤ r) : m.Tls J Ds 𝒲 w η r' T₄ τ where
  T40 := T.T40
  τ0 := T.τ0
  hτ P hP h1 := T.hτ P hP fun k => (h1 k).trans h
  hT4 := (Finset.sum_le_sum_of_subset fun c hc => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨h1, h2, fun k => (h3 k).trans h⟩).trans T.hT4

include G in
/-- 由二阶矩与尾项得到归纳中的全部量。 -/
lemma Tls.hy {w : ℝ} (T : m.Tls J Ds 𝒲 w η r T₄ τ) (hS0 : 0 ≤ S)
    (hS : ∀ P ∈ (m.lo J Ds).Cs, (∀ k, |ctr m.s.L P k| ≤ r) → ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (S * ZZ 𝒲)) : m.Hy J Ds 𝒲 w η r S (S + τ) T₄ where
  S0 := hS0
  S40 := add_nonneg hS0 T.τ0
  T40 := T.T40
  hS := hS
  hS4 P hP h1 := by
    have hZ := G.ZZ_pos
    have ht7 : 0 < ((m.s.L : ℝ) ^ J) ^ 7 := by have := m.s.L0; positivity
    have h2 : ∀ u, ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) * 𝒲 u ≤ ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u +
        (if ((m.s.L : ℝ) ^ J) ^ 7 < (m.lo J Ds).bQ (m.bJ J u) P ^ 2 then ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) else 0) * 𝒲 u := fun u => by
      rw [← add_mul]
      refine mul_le_mul_left ?_ _
      split_ifs with h3
      · exact le_add_self
      · rw [add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [not_lt] at h3
        rw [inv_mul_le_iff₀ ht7]
        have : (m.lo J Ds).bQ (m.bJ J u) P ^ 4 = (m.lo J Ds).bQ (m.bJ J u) P ^ 2 * (m.lo J Ds).bQ (m.bJ J u) P ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    refine (lintegral_mono h2).trans ?_
    have m1 : Measurable fun u => ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u := ((bQ_meas P).pow_const 2).ennreal_ofReal.mul G.meas
    rw [lintegral_add_left m1, add_mul, ENNReal.ofReal_add (mul_nonneg hS0 hZ.le) (mul_nonneg T.τ0 hZ.le)]
    exact add_le_add (hS P hP h1) (T.hτ P hP h1)
  hT4 := T.hT4

lemma mar_nonneg {k : ℕ} {d : ℝ} (hd : 0 ≤ d) : 0 ≤ mar m J mw k d := by
  have h1 : 0 ≤ ⌈d⌉ := Int.ceil_nonneg hd
  unfold mar; positivity

include G in
lemma E0_nonneg (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (hρ : 0 ≤ m.s.ρ₀) (h : HΔ m.s) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) : 0 ≤ E0 v J Ds 𝒲 mw T₄ τ h d k := by
  have h1 := G.δ_nonneg; have h2 := T.T40; have h3 := T.τ0; have h5 := Dt_nonneg (s := m.lo J Ds); have h6 := Kv_nonneg (v.low J Ds) mw
  have h7 : 0 ≤ Real.log (1 / ZZ 𝒲) := Real.log_nonneg ((one_le_div G.ZZ_pos).2 G.ZZ_le)
  have h8 := Cr_nonneg (v.low J Ds) (show 0 ≤ (m.lo J Ds).ρ₀ from hρ); have h9 := (θv_pos (v.low J Ds)).le
  have hV : 0 ≤ VBd v J Ds 𝒲 mw 0 0 T₄ k := by unfold VBd; positivity
  have hN := NBd_nonneg (m := m) (v := v) (J := J) (Ds := Ds) (Cg := Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) (K := 2 * δδ v 𝒲) (κs_pos (v := v) (J := J) (Ds := Ds) (mw := mw) h).le hV
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ G.ZZ_pos]; linarith [G.ZZ_le])
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have hL := m.s.L0; have hc := c0_pos m.s
  unfold E0 PTd; positivity

include G in
/-- **递推。** -/
theorem S_iter (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (hJ : J ≤ m.s.J) (Sm' : SM (v.low J Ds)) (M : SMw (v.low J Ds) η mw) (hr : 2 * (r + 1) ≤ m.s.ρ₀) (hρ : 0 ≤ m.s.ρ₀) (hR : (m.s.M : ℝ) + 1 ≤ m.Rg)
    (h : HΔ m.s) (hN : 2 ≤ m.s.N) (k : ℕ) {d : ℝ} (hd : Cdec m.s h (m.s.N + 5) * (m.s.L : ℝ) ^ J ≤ d) (hS0 : 0 ≤ S)
    (hS : ∀ P ∈ (m.lo J Ds).Cs, (∀ k, |ctr m.s.L P k| ≤ r) → ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (S * ZZ 𝒲)) (q : ℕ) :
    ∀ P ∈ (m.lo J Ds).Cs, (∀ i, |ctr m.s.L P i| ≤ r - q * mar m J mw k d) → ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤
      ENNReal.ofReal (((1 / 2) ^ q * S + 2 * E0 v J Ds 𝒲 mw T₄ τ h d k) * ZZ 𝒲) := by
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have hd0 : 0 ≤ d := le_trans (by have := m.s.L0; positivity) hd
  have hE := E0_nonneg (v := v) G T hρ h hd0 k
  have hZ := G.ZZ_pos
  have hmar := mar_nonneg (m := m) (J := J) (mw := mw) (k := k) hd0
  induction q with
  | zero =>
    intro P hP h1
    refine (hS P hP fun i => by simpa using h1 i).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    rw [pow_zero, one_mul]; linarith
  | succ q ih =>
    set Sq := (1 / 2 : ℝ) ^ q * S + 2 * E0 v J Ds 𝒲 mw T₄ τ h d k with hSq
    have hSq0 : 0 ≤ Sq := by positivity
    have hle : r - q * mar m J mw k d ≤ r := by have : 0 ≤ (q : ℤ) * mar m J mw k d := by positivity
                                                linarith
    have H := (T.mono hle).hy G hSq0 ih
    intro P hP h1
    refine (S_step G H hJ Sm' M (by linarith) hρ hR h hN k hd (r' := r - (q + 1 : ℕ) * mar m J mw k d) (by push_cast; linarith) (κs_pos (v := v) (J := J) (Ds := Ds) (mw := mw) h) P hP h1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    rw [PTd_lin, VBd_lin]
    have hκ := κs_le (v := v) (J := J) (Ds := Ds) (mw := mw) h
    set c := c0 m.s; set pB := PB v J Ds h; set kv := Kv (v.low J Ds) mw; set κ := κs v J Ds mw h; set V0 := VBd v J Ds 𝒲 mw 0 0 T₄ k
    have e1 : E0 v J Ds 𝒲 mw T₄ τ h d k = τ / 4 + c * (PTd v J Ds 𝒲 h (m.s.N + 5) d κ 0 + κ * pB * V0) := by unfold E0; rw [PTd_lin]
    have e2 : c * (PTd v J Ds 𝒲 h (m.s.N + 5) d κ 0 + κ * pB * (V0 + kv * (Sq + (Sq + τ)))) = c * (PTd v J Ds 𝒲 h (m.s.N + 5) d κ 0 + κ * pB * V0) + (c * pB * kv * κ) * (2 * Sq + τ) := by ring
    have h2 : (c * pB * kv * κ) * (2 * Sq + τ) ≤ 1 / 4 * (2 * Sq + τ) := mul_le_mul_of_nonneg_right hκ (by have := T.τ0; positivity)
    rw [e2]
    have e3 : (1 / 2 : ℝ) ^ (q + 1) * S = 1 / 2 * ((1 / 2) ^ q * S) := by ring
    rw [e3]
    linarith

include G in
/-- 初始的粗界。 -/
theorem S_crude (hJ : J ≤ m.s.J) (h : HΔ m.s) {P : Blk} (hP : ∀ i, |ctr m.s.L P i| ≤ r) (hr : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg) :
    ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (c0 m.s * (36 * Cdec m.s h (m.s.N + 5) * Real.log (2 / ZZ 𝒲)) * ZZ 𝒲) := by
  obtain ⟨hC1, hdec⟩ := Cdec_spec m.s h (m.s.N + 5)
  set C := Cdec m.s h (m.s.N + 5) with hC
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ G.ZZ_pos]; linarith [G.ZZ_le])
  have ht1 : 1 ≤ (m.s.L : ℝ) ^ J := one_le_pow₀ m.s.L1.le
  refine bQ_of_pt G (by positivity) fun x hx α hα => ?_
  have hx' : ‖x‖ < m.Rg := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := (r : ℝ) + 2 * (m.s.L : ℝ) ^ J) ?_).2 fun i => ?_) hr
    · have h1 : (0 : ℝ) ≤ r := by exact_mod_cast (abs_nonneg _).trans (hP 0)
      positivity
    · rw [Real.norm_eq_abs]; exact pt_reg hP hx i
  obtain ⟨g, hg, w₁, w₂, e1, -, -, n1, n2, n3, -⟩ := hdec α hα _ ht1 x _ le_rfl
  have ht0 : 0 < (m.s.L : ℝ) ^ J := by linarith
  have hn : ‖m.s.D.lm ((m.s.L : ℝ) ^ J) α • m.s.D.kvT (m.s.L * (m.s.L : ℝ) ^ J) α x‖ ^ 2 ≤ 9 * C := by
    rw [e1]
    set a := w₁; set b := m.s.D.Fs hg
    have k1 : ‖a + (b + w₂)‖ ≤ ‖a‖ + (‖b‖ + ‖w₂‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have k2 : ‖a + (b + w₂)‖ ^ 2 ≤ (‖a‖ + (‖b‖ + ‖w₂‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k1 2
    have k3 : ‖w₂‖ ^ 2 ≤ C := n3.trans (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 (le_mul_of_one_le_left ht0.le hC1)) (by norm_num)))
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖w₂‖), sq_nonneg (‖b‖ - ‖w₂‖)]
  have h2 := far_sq G _ hn (by positivity)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h2.trans (le_of_eq (by congr 1; ring)))
  filter_upwards [bJ_X hJ α hx', m.X_comb (m.s.D.lm ((m.s.L : ℝ) ^ J) α) 0 (m.s.D.kvT (m.s.L * (m.s.L : ℝ) ^ J) α x) 0] with u a1 a2
  rw [zero_smul, add_zero, zero_mul, add_zero] at a2
  rw [show (m.s.L : ℝ) ^ (J + 1) = m.s.L * (m.s.L : ℝ) ^ J by ring] at a1
  rw [a1, ← a2]

end

end Md

end FC

end Flow

end ConformalPhi4
