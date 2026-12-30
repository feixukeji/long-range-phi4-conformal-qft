/-
较小的尺度 `t ≤ L^J` 上，`L^J` 尺度的最粗的场的范数的二阶矩。
-/
import ConformalPhi4.GloU

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma CD.lm_mono (D : CD) {t t' : ℝ} (ht : 0 < t) (h : t ≤ t') (hΔ : 0 ≤ D.Δ) (α : List (Fin 3)) : D.lm t α ≤ D.lm t' α := by
  unfold CD.lm; exact Real.rpow_le_rpow ht.le h (by positivity)

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r r' : ℤ} {S S₄ T₄ τ : ℝ} {h : HΔ m.s} {d : ℝ} {k q : ℕ}

variable (J 𝒲) in
/-- 一点处的导数的平方乘权，单位 `t`。 -/
noncomputable def ptG (t : ℝ) (α : List (Fin 3)) (u : m.Om) (y : E3) : ℝ≥0∞ := ENNReal.ofReal ((m.s.D.lm t α * (pw α (m.bJ J u) : E3 → ℝ) y) ^ 2) * 𝒲 u

include G in
lemma ptG_meas (t : ℝ) (α : List (Fin 3)) : Measurable (Function.uncurry (ptG J 𝒲 t α)) :=
  ((((pw_joint α).comp (((m.bJ_meas J).comp measurable_fst).prodMk measurable_snd)).const_mul _).pow_const 2).ennreal_ofReal.mul (G.meas.comp measurable_fst)

include G in
lemma ptG_meas1 (t : ℝ) (α : List (Fin 3)) (y : E3) : Measurable fun u => ptG J 𝒲 t α u y :=
  (((((ev_meas_at y).comp ((pw_meas α).comp (m.bJ_meas J)))).const_mul _).pow_const 2).ennreal_ofReal.mul G.meas

include G in
/-- 由各点的二阶矩得到范数的二阶矩。 -/
theorem bn_of_pt {t : ℝ} (ht0 : 0 < t) (z : E3) {A : ℝ} (hA : 0 ≤ A) (h : ∀ x ∈ bx2 t z, ∀ α : List (Fin 3), α.length ≤ m.s.N + 5 → ∫⁻ u, ptG J 𝒲 t α u x ∂m.P ≤ ENNReal.ofReal (A * ZZ 𝒲)) :
    ∫⁻ u, ENNReal.ofReal (bn m.s.D.Δ (m.s.N + 2) t z (m.bJ J u) ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (c0 m.s * A * ZZ 𝒲) := by
  obtain ⟨hC0, hC⟩ := (bn_sob m.s.D (m.s.N + 2)).choose_spec
  set C := (bn_sob m.s.D (m.s.N + 2)).choose with hCd
  have hZ := G.ZZ_pos
  have h1 : ∀ u, ENNReal.ofReal (bn m.s.D.Δ (m.s.N + 2) t z (m.bJ J u) ^ 2) * 𝒲 u ≤ ENNReal.ofReal (C * t⁻¹ ^ 3) * ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 m.s.D (m.s.N + 5) t (m.bJ J u) y) * 𝒲 u := fun u => by
    rw [lintegral_mul_const' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (G.le1 u)), ← mul_assoc]
    exact mul_le_mul_left (hC t ht0 z (m.bJ J u)) _
  have e1 : ∀ u y, ENNReal.ofReal (sq2 m.s.D (m.s.N + 5) t (m.bJ J u) y) * 𝒲 u = ∑ α ∈ wds (m.s.N + 5), ptG J 𝒲 t α u y := fun u y => by
    rw [sq2, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_mul]; rfl
  have hj' : Measurable (Function.uncurry fun (u : m.Om) (y : E3) => ∑ α ∈ wds (m.s.N + 5), ptG J 𝒲 t α u y) := Finset.measurable_sum _ fun α _ => ptG_meas G t α
  have h1' : ∀ u, ENNReal.ofReal (bn m.s.D.Δ (m.s.N + 2) t z (m.bJ J u) ^ 2) * 𝒲 u ≤ ENNReal.ofReal (C * t⁻¹ ^ 3) * ∫⁻ y in bx2 t z, ∑ α ∈ wds (m.s.N + 5), ptG J 𝒲 t α u y := fun u => by
    have := h1 u; simp only [e1] at this; exact this
  refine (lintegral_mono h1').trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hj'.aemeasurable]
  have h2 : ∀ y ∈ bx2 t z, ∫⁻ u, ∑ α ∈ wds (m.s.N + 5), ptG J 𝒲 t α u y ∂m.P ≤ ENNReal.ofReal ((wds (m.s.N + 5)).card * A * ZZ 𝒲) := fun y hy => by
    rw [lintegral_finsetSum _ fun α _ => ptG_meas1 G t α y]
    refine (Finset.sum_le_sum fun α hα => h y hy α (mem_wds.1 hα)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  refine (mul_le_mul_right (setLIntegral_mono measurable_const h2) _).trans (le_of_eq ?_)
  rw [setLIntegral_const, bx2_vol ht0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [c0, ← hCd]; field_simp

variable (v mw) in
/-- 常数。 -/
noncomputable def k7' (h : HΔ m.s) : ℝ := (1 + c0 m.s * k2' v mw h) + (2 * k3' v mw h + 1)

lemma k7_nonneg (h : HΔ m.s) : 0 ≤ k7' v mw h := by
  have := k2_nonneg (v := v) (mw := mw) h; have := k3_nonneg (v := v) (mw := mw) h; have := c0_pos m.s
  unfold k7'; positivity

include G in
/-- **`L^J` 尺度的最粗的场在较小的尺度上的范数。** -/
theorem bs_bd (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (C : Cnd m v J Ds η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    {t : ℝ} (ht : 0 < t) (htJ : t ≤ (m.s.L : ℝ) ^ J) {z : E3} {r'' : ℤ} (hz : ∀ i, |z i| ≤ r'') (hr'' : r'' + mar m J mw k d ≤ r') :
    ∫⁻ u, ENNReal.ofReal (bn m.s.D.Δ (m.s.N + 2) t z (m.bJ J u) ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (k7' v mw h * Φb v J Ds 𝒲 T₄ τ d k q * ZZ 𝒲) := by
  obtain ⟨H, hV⟩ := hy_bd G T C hRg
  have hJ := C.hJ
  have hΦ1 := Φ_ge1 (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  have hE := (E0_Φ (v := v) (mw := mw) G T.T40 T.τ0 C.hρ h C.d0 (J := J) (Ds := Ds) k q).2
  obtain ⟨p1, p2, p3, p4⟩ := Φ_parts (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  have hk3 := k3_nonneg (v := v) (mw := mw) h
  have hτΦ : τ ≤ Φb v J Ds 𝒲 T₄ τ d k q := by
    have hJ0 : 0 ≤ Dt (m.lo J Ds) := Dt_nonneg
    have hδ2 : 0 ≤ δδ v 𝒲 ^ 2 := sq_nonneg _
    have := T.T40
    unfold Φb; linarith
  set Φ := Φb v J Ds 𝒲 T₄ τ d k q with hΦ
  have hZ := G.ZZ_pos
  have hL0 := m.s.L0
  have hc0 := c0_pos m.s
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) C.hd
  set κ := κs v J Ds mw h with hκd
  have hκ : 0 < κ := κs_pos h
  set V := VBd v J Ds 𝒲 mw (k3' v mw h * Φ) (k3' v mw h * Φ + τ) T₄ k with hVd
  have hV0 : 0 ≤ V := VBd_nonneg G H C.hρ k
  have hδ := G.δ_nonneg
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ hZ]; linarith [G.ZZ_le])
  have hPT : 0 ≤ PTd v J Ds 𝒲 h (m.s.N + 5) d κ V := by
    have := NBd_nonneg (m := m) (v := v) (J := J) (Ds := Ds) (Cg := Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) (K := 2 * δδ v 𝒲) hκ.le hV0
    unfold PTd; positivity
  -- 常数
  have hbd : c0 m.s * PTd v J Ds 𝒲 h (m.s.N + 5) d κ V ≤ k7' v mw h * Φ := by
    rw [hVd, PTd_lin, VBd_lin]
    have hκ4 := κs_le (v := v) (J := J) (Ds := Ds) (mw := mw) h
    have e1 : E0 v J Ds 𝒲 mw T₄ τ h d k = τ / 4 + c0 m.s * (PTd v J Ds 𝒲 h (m.s.N + 5) d κ 0 + κ * PB v J Ds h * VBd v J Ds 𝒲 mw 0 0 T₄ k) := by unfold E0; rw [PTd_lin]
    have h2 := mul_le_mul_of_nonneg_right hκ4 (show 0 ≤ k3' v mw h * Φ + (k3' v mw h * Φ + τ) by have := T.τ0; positivity)
    have := T.τ0
    unfold k7'
    rw [← hκd] at h2
    have h3 : k3' v mw h * Φ + (k3' v mw h * Φ + τ) ≤ (2 * k3' v mw h + 1) * Φ := by linarith
    have h4 : 0 ≤ (2 * k3' v mw h + 1) * Φ := by positivity
    linarith
  -- 边距
  have hrr : r' ≤ r := C.rr
  have hmr : ((r'' : ℤ) : ℝ) + (d + 5 * (m.s.L : ℝ) ^ J + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ)) ≤ r' := by
    have h1 : ((r'' + mar m J mw k d : ℤ) : ℝ) ≤ r' := by exact_mod_cast hr''
    have h2 : ((mar m J mw k d : ℤ) : ℝ) = (⌈d⌉ : ℤ) + 5 * (m.s.L : ℝ) ^ J + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) := by
      have e : r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw = 2 * m.s.L ^ (J + 1) + k * ((140 + Cn m.s * mw) * m.s.L ^ (J + 1)) := rfl
      rw [e]; unfold mar; push_cast; ring
    have h3 := Int.le_ceil d
    push_cast at h1 h2 ⊢
    linarith
  have hr0 : 0 ≤ r' := by
    have h1 := mar_nonneg (m := m) (J := J) (mw := mw) (k := k) C.d0
    have h2 : (0 : ℝ) ≤ r'' := (abs_nonneg _).trans (hz 0)
    have h3 : 0 ≤ r'' := by exact_mod_cast h2
    linarith
  have hrM : (r' : ℝ) ≤ m.s.M := by
    have h1 := m.s.hM; have h2 := C.hr; have h3 : r' ≤ m.s.M := by omega
    exact_mod_cast h3
  have hnn : (0 : ℝ) ≤ (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) := Nat.cast_nonneg _
  have hLJ : 0 < (m.s.L : ℝ) ^ J := by positivity
  have hΔ0 : 0 ≤ m.s.D.Δ := by linarith [m.s.Δ1]
  refine (bn_of_pt G ht z hPT fun x hx α hα => ?_).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbd hZ.le))
  have hxb : ∀ i, |x i| ≤ r'' + 2 * (m.s.L : ℝ) ^ J := fun i => by
    have h1 := Set.mem_pi.1 hx i (mem_univ _)
    have h2 := abs_le.1 (hz i)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have h5 := pt_sq G H hJ (C.sm.low J C.hD) (C.M.low J Ds) (by have := C.hr; omega : 2 * (r' + 1) ≤ m.s.ρ₀) C.hρ C.hR h C.hN (m.s.N + 5) k α hα C.hd (x₀ := x) (fun y hy i => ?_) (fun a ha i => ?_) hκ
  · refine le_trans (lintegral_mono fun u => ?_) h5
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (m.s.D.lm_pos ht α).le (m.s.D.lm_mono ht htJ hΔ0 α) 2) (sq_nonneg _)
  · have h1 := (norm_le_pi_norm (y - x) i).trans hy
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i); have h3 := hxb i
    linarith
  · have h1 := (norm_le_pi_norm ((ct (m.lo J Ds).L ⟨(m.lo J Ds).J, a⟩ : E3) - x) i).trans (Finset.mem_filter.1 ha).2
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    have h1' : |((zJ (m.lo J Ds) a i : ℤ) : ℝ) - x i| ≤ d + 3 * (m.s.L : ℝ) ^ J := h1
    have h2 := abs_sub_abs_le_abs_sub ((zJ (m.lo J Ds) a i : ℤ) : ℝ) (x i); have h3 := hxb i
    have h4 : |((zJ (m.lo J Ds) a i : ℤ) : ℝ)| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) ≤ r' := by linarith
    exact_mod_cast h4

end

end Md

end FC

end Flow

end ConformalPhi4
