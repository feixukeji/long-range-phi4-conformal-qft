/-
引理 15.12（对整个模型）：最粗的场在一点的导数的二阶矩。
-/
import ConformalPhi4.GloK

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma Fs_smul {D : CD} {g : Sm} (hg : Cs g) (c : ℝ) : D.Fs (smul_cs hg c) = c • D.Fs hg := by
  refine Lp.ext ?_
  filter_upwards [(D.Fv_mem (sm_m (c • g)) (sm_i (smul_cs hg c))).coeFn_toLp, (D.Fv_mem (sm_m g) (sm_i hg)).coeFn_toLp, Lp.coeFn_smul c (D.Fs hg)] with p h1 h2 h3
  rw [h3, Pi.smul_apply, smul_eq_mul]
  rw [show D.Fs (smul_cs hg c) p = _ from h1, show D.Fs hg p = _ from h2]
  unfold CD.Fv
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _)

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r : ℤ} {S S₄ T₄ : ℝ}

/-- 归一化用的常数 `M = 40 c C + 1`。 -/
noncomputable def Mc' (s : SD) (h : HΔ s) (n : ℕ) : ℝ := 40 * cSm s * Cdec s h n + 1

lemma Mc'_ge (s : SD) (h : HΔ s) (n : ℕ) : 1 ≤ Mc' s h n := by
  have := cSm_nonneg (s := s); have := (Cdec_spec s h n).1
  have : 0 ≤ 40 * cSm s * Cdec s h n := by positivity
  unfold Mc'; linarith

variable (v J Ds 𝒲) in
/-- 一点处的二阶矩的界，`V` 是能量的界。 -/
noncomputable def PTd (h : HΔ m.s) (n : ℕ) (d κ V : ℝ) : ℝ :=
  3 * (8 * δδ v 𝒲 ^ 2 + 32 * Real.exp (Cdec m.s h n / 2)) +
  3 * (Mc' m.s h n ^ 2 * (NBd v J Ds (Cdec m.s h n / Mc' m.s h n) κ (2 * δδ v 𝒲) V + 64 * Real.exp (Cdec m.s h n / 2))) +
  3 * (4 * (Cdec m.s h n * ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ)) * Real.log (2 / ZZ 𝒲))

include G in
lemma VBd_nonneg (H : m.Hy J Ds 𝒲 (ww m J mw) η r S S₄ T₄) (hρ : 0 ≤ m.s.ρ₀) (n : ℕ) : 0 ≤ VBd v J Ds 𝒲 mw S S₄ T₄ n := by
  have h1 := H.S0; have h2 := H.S40; have h3 := H.T40; have h4 := G.δ_nonneg; have h5 := Dt_nonneg (s := m.lo J Ds); have h6 := Kv_nonneg (v.low J Ds) mw
  have h7 : 0 ≤ Real.log (1 / ZZ 𝒲) := Real.log_nonneg ((one_le_div G.ZZ_pos).2 G.ZZ_le)
  have h8 := Cr_nonneg (v.low J Ds) (show 0 ≤ (m.lo J Ds).ρ₀ from hρ); have h9 := (θv_pos (v.low J Ds)).le
  unfold VBd; positivity

lemma NBd_nonneg {Cg κ K V : ℝ} (hκ : 0 ≤ κ) (hV : 0 ≤ V) : 0 ≤ NBd v J Ds Cg κ K V := by
  have hI := I4_nonneg; have hL := m.s.L0; have hg0 := v.g0; have := nJ_nonneg (s := m.lo J Ds) (r1 (m.lo J Ds))
  unfold NBd Aκ Bκ; positivity

/-- 场在区域中与检验函数的积分是线性泛函。 -/
lemma φ_Fs {g : Sm} (hg : Cs g) (hgR : ∀ x : E3, (g : E3 → ℝ) x ≠ 0 → ‖x‖ < m.Rg) : ∀ᵐ u ∂m.P, ∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x = m.X (m.s.D.Fs hg) u := m.φ_int (sm_cont g) hg hgR

include G in
/-- **最粗的场在一点的导数的二阶矩。** -/
theorem pt_sq (H : m.Hy J Ds 𝒲 (ww m J mw) η r S S₄ T₄) (hJ : J ≤ m.s.J) (Sm' : SM (v.low J Ds)) (M : SMw (v.low J Ds) η mw) (hr : 2 * (r + 1) ≤ m.s.ρ₀) (hρ : 0 ≤ m.s.ρ₀) (hR : (m.s.M : ℝ) + 1 ≤ m.Rg)
    (h : HΔ m.s) (hN : 2 ≤ m.s.N) (n k : ℕ) (α : List (Fin 3)) (hα : α.length ≤ n) {x₀ : E3} {d : ℝ} (hd : Cdec m.s h n * (m.s.L : ℝ) ^ J ≤ d) (hreg : ∀ y : E3, ‖y - x₀‖ ≤ d → ∀ k, |y k| ≤ m.s.M)
    (hz : ∀ a ∈ An (m.lo J Ds) x₀ d, ∀ i, |zJ (m.lo J Ds) a i| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) ≤ r) {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ u, ENNReal.ofReal ((m.s.D.lm ((m.s.L : ℝ) ^ J) α * (pw α (m.bJ J u) : E3 → ℝ) x₀) ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (PTd v J Ds 𝒲 h n d κ (VBd v J Ds 𝒲 mw S S₄ T₄ k) * ZZ 𝒲) := by
  obtain ⟨hC1, hdec⟩ := Cdec_spec m.s h n
  set C := Cdec m.s h n with hCd
  set t := (m.s.L : ℝ) ^ J with ht
  have ht1 : 1 ≤ t := one_le_pow₀ m.s.L1.le
  have ht0 : 0 < t := by linarith
  obtain ⟨g, hg, w₁, w₂, e1, g1, g2, n1, n2, n3, ho⟩ := hdec α hα t ht1 x₀ d hd
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hδ := G.δ_nonneg
  have hZ := G.ZZ_pos
  have hZ0 : ZZ (m.WW₀ v) = Real.exp (δδ v 𝒲) * ZZ 𝒲 := by
    rw [δδ, Real.exp_log (div_pos (m.WW₀_gw v).ZZ_pos hZ), div_mul_cancel₀ _ hZ.ne']
  -- 区域
  have hball : ∀ y : E3, ‖y - x₀‖ ≤ d → ‖y‖ < m.Rg := fun y hy => by
    have h1 : ‖y‖ ≤ m.s.M := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => by rw [Real.norm_eq_abs]; exact hreg y hy i
    linarith
  have hx₀ : ‖x₀‖ < m.Rg := hball x₀ (by rw [sub_self, norm_zero]; exact hd0.le)
  have hgR : ∀ x : E3, (g : E3 → ℝ) x ≠ 0 → ‖x‖ < m.Rg := fun x hx => hball x (by by_contra h1; exact hx (g1 x (not_le.1 h1)))
  -- 归一化的检验函数
  set Mn := Mc' m.s h n with hMn
  have hM1 : 1 ≤ Mn := Mc'_ge m.s h n
  have hM0 : 0 < Mn := by linarith
  set g' := Mn⁻¹ • g with hg'
  have T : TF (m.lo J Ds) g' x₀ d (C / Mn) := by
    refine ⟨smul_cs hg _, by positivity, fun y hy => ?_, fun l hl y => ?_⟩
    · show Mn⁻¹ * (g : E3 → ℝ) y = 0
      rw [g1 y hy, mul_zero]
    · rw [hg', map_smul]
      show |Mn⁻¹ * (pw l g : E3 → ℝ) y| ≤ _
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ Mn⁻¹ * (C * t ^ (m.s.D.Δ - 3) * t⁻¹ ^ l.length * vp t x₀ y) := mul_le_mul_of_nonneg_left (g2 l hl y) (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; show _ = C * Mn⁻¹ * t ^ (m.s.D.Δ - 3) * t⁻¹ ^ l.length * vp t x₀ y; ring
  have hcS := cSm_nonneg (s := m.s)
  have hcC : 40 * cSm (m.lo J Ds) * (C / Mn) ≤ 1 := by
    show 40 * cSm m.s * (C / Mn) ≤ 1
    rw [← mul_div_assoc, div_le_one hM0, hMn, Mc']; linarith
  have hnear := near_glo G H hJ Sm' M hr hρ k T hreg h.Δ34 hcC hN hz hκ (K := 2 * δδ v 𝒲) (by positivity)
  have hFs' : ‖m.s.D.Fs T.cs‖ ^ 2 ≤ C := by
    have h1 : m.s.D.Fs T.cs = Mn⁻¹ • m.s.D.Fs hg := Fs_smul hg _
    rw [h1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    have h2 : Mn⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hM1)
    exact (mul_le_of_le_one_left (sq_nonneg _) h2).trans n2
  have hV0 := VBd_nonneg G H hρ k
  have hNB := NBd_nonneg (m := m) (v := v) (J := J) (Ds := Ds) (Cg := C / Mn) (K := 2 * δδ v 𝒲) hκ.le hV0
  set NB := NBd v J Ds (C / Mn) κ (2 * δδ v 𝒲) (VBd v J Ds 𝒲 mw S S₄ T₄ k) with hNBd
  have hexp : ∀ (a : ℝ) {N : ℝ}, 0 ≤ a → N ≤ C → ENNReal.ofReal (a * Real.exp (-(2 * δδ v 𝒲) / 2) * Real.exp (N / 2)) * ENNReal.ofReal (ZZ (m.WW₀ v)) ≤ ENNReal.ofReal (a * Real.exp (C / 2) * ZZ 𝒲) := fun a N ha hN => by
    rw [← ENNReal.ofReal_mul (by positivity), hZ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-(2 * δδ v 𝒲) / 2) * Real.exp (δδ v 𝒲) = 1 := by rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    calc _ = a * Real.exp (N / 2) * ZZ 𝒲 * (Real.exp (-(2 * δδ v 𝒲) / 2) * Real.exp (δδ v 𝒲)) := by ring
      _ = a * Real.exp (N / 2) * ZZ 𝒲 := by rw [e, mul_one]
      _ ≤ _ := by gcongr
  have q1 : ∫⁻ u, ENNReal.ofReal (m.X w₁ u ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal ((8 * δδ v 𝒲 ^ 2 + 32 * Real.exp (C / 2)) * ZZ 𝒲) := by
    refine (orth_sq G hR w₁ ho (K := 2 * δδ v 𝒲) (by positivity)).trans ((add_le_add le_rfl (hexp 32 (by norm_num) n1)).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have q2 : ∫⁻ u, ENNReal.ofReal ((∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal ((NB + 64 * Real.exp (C / 2)) * ZZ 𝒲) := by
    refine hnear.trans ((add_le_add le_rfl (hexp 64 (by norm_num) hFs')).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have q3 := far_sq G w₂ (N := C * (t / d) ^ (438 / 100 : ℝ)) n3 (by positivity)
  -- 分解
  have hT : (m.s.L : ℝ) ^ (J + 1) = m.s.L * t := by rw [ht, pow_succ]; ring
  have hae : ∀ᵐ u ∂m.P, m.s.D.lm t α * (pw α (m.bJ J u) : E3 → ℝ) x₀ = m.X w₁ u + (Mn * ∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) + m.X w₂ u := by
    filter_upwards [bJ_X hJ α hx₀, m.X_comb (m.s.D.lm t α) 0 (m.s.D.kvT (m.s.L * t) α x₀) 0, m.X_comb 1 1 w₁ (m.s.D.Fs hg + w₂), m.X_comb 1 1 (m.s.D.Fs hg) w₂, φ_Fs hg hgR] with u a1 a2 a3 a4 a5
    rw [hT] at a1
    rw [zero_smul, add_zero, zero_mul, add_zero, e1] at a2
    rw [one_smul, one_smul, one_mul, one_mul] at a3 a4
    have a6 : Mn * ∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x = ∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show Mn * (Mn⁻¹ * (g : E3 → ℝ) x * _) = _
      rw [mul_assoc, ← mul_assoc Mn, mul_inv_cancel₀ hM0.ne', one_mul]
    rw [a1, ← a2, a3, a4, a6, a5]; ring
  have hgm := φg_meas (m := m) g'
  have hX1 := m.X_meas w₁; have hX2 := m.X_meas w₂
  have hpt : ∀ᵐ u ∂m.P, ENNReal.ofReal ((m.s.D.lm t α * (pw α (m.bJ J u) : E3 → ℝ) x₀) ^ 2) * 𝒲 u ≤
      ENNReal.ofReal 3 * (ENNReal.ofReal (m.X w₁ u ^ 2) * 𝒲 u) + ENNReal.ofReal (3 * Mn ^ 2) * (ENNReal.ofReal ((∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u) + ENNReal.ofReal 3 * (ENNReal.ofReal (m.X w₂ u ^ 2) * 𝒲 u) := by
    filter_upwards [hae] with u hu
    rw [hu]
    set a := m.X w₁ u; set b := ∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x; set c := m.X w₂ u
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith [sq_nonneg (a - Mn * b), sq_nonneg (a - c), sq_nonneg (Mn * b - c)]
  refine (lintegral_mono_ae hpt).trans ?_
  have m1 : Measurable fun u => ENNReal.ofReal 3 * (ENNReal.ofReal (m.X w₁ u ^ 2) * 𝒲 u) := ((hX1.pow_const 2).ennreal_ofReal.mul G.meas).const_mul _
  have m2 : Measurable fun u => ENNReal.ofReal (3 * Mn ^ 2) * (ENNReal.ofReal ((∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u) := ((hgm.pow_const 2).ennreal_ofReal.mul G.meas).const_mul _
  have m12 : Measurable fun u => ENNReal.ofReal 3 * (ENNReal.ofReal (m.X w₁ u ^ 2) * 𝒲 u) + ENNReal.ofReal (3 * Mn ^ 2) * (ENNReal.ofReal ((∫ x, (g' : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u) := m1.add m2
  rw [lintegral_add_left m12, lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (add_le_add (mul_le_mul_right q1 _) (mul_le_mul_right q2 _)) (mul_le_mul_right q3 _)).trans (le_of_eq ?_)
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ hZ]; linarith [G.ZZ_le])
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold PTd
  rw [← hCd, ← hMn, ← hNBd]; ring

end

end Md

end FC

end Flow

end ConformalPhi4
