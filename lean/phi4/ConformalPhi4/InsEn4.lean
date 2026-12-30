/-
单位块上能量的期望的一致界：对外层噪声积分，用于区域族。
-/
import ConformalPhi4.InsEn3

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

variable {m : Md} {v : VB m.s} {J : ℕ}

/-- 对外层噪声积分。 -/
theorem glo_e4 (hJ : J ≤ m.s.J) (hJ1 : 1 ≤ J) (S : SM v) {p : Pos} {c C θ : ℝ} (I : InsP v (e4 p) {⟨0, p⟩} c C θ)
    (hout : ∀ k, 2 * (|p k| + (r1 (m.lo J ∅) : ℕ) + 1) ≤ m.s.ρ₀) {A : ℝ}
    (hA : ∫⁻ u, ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) p (r1 (m.lo J ∅))) ∂m.P ≤ ENNReal.ofReal A) :
    ∫⁻ u, OW v (e4 p) u ∂m.P ≤ ENNReal.ofReal (c + C * θ) * ENNReal.ofReal (Zc v) + ENNReal.ofReal (2 / v.g₀) * ENNReal.ofReal A := by
  have hg := v.g0
  have G := m.WW₀_gw v
  have hz := G.zu_meas (J := J) (Ds := ∅)
  have hZ := G.int_z (Ds := ∅) hJ
  have e1 : ∀ u, ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) = ∫⁻ σ, (v.low J ∅).W0 (m.bJ J u) σ ∂(μC (s := m.lo J ∅) (m.bJ J u)) := fun u => by
    rw [G.zu_eq]; exact lintegral_congr fun σ => (W0_eq hJ u σ).symm
  have e2 : ∫⁻ u, OW v (e4 p) u ∂m.P = ∫⁻ u, ∫⁻ σ, WO (v.low J ∅) (m.bJ J u) (e4 p) σ ∂(μC (s := m.lo J ∅) (m.bJ J u)) ∂m.P := by
    rw [m.lint (Ds := ∅) hJ (OW_meas (e4_meas p))]
    exact lintegral_congr fun u => lintegral_congr fun σ => OW_mrg hJ (e4_nonneg p) u σ
  have key := fun u => fix_e4 (s := m.lo J ∅) (v := v.low J ∅) (b := m.bJ J u) (S.low J ⟨0, by simp⟩) hJ1 hout (I.low J ∅)
  rw [e2]
  calc _ ≤ ∫⁻ u, (ENNReal.ofReal (c + C * θ) * ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) +
        ENNReal.ofReal (2 / v.g₀) * ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) p (r1 (m.lo J ∅)))) ∂m.P := lintegral_mono fun u => by
        rw [e1, zu0_eq hJ u, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / v.g₀)]
        exact key u
    _ = ENNReal.ofReal (c + C * θ) * ENNReal.ofReal (Zc v) + ENNReal.ofReal (2 / v.g₀) * ∫⁻ u, ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) p (r1 (m.lo J ∅))) ∂m.P := by
        rw [lintegral_add_left (hz.ennreal_ofReal.const_mul _), lintegral_const_mul _ hz.ennreal_ofReal, hZ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hA _)

/-- **中心附近每个单位块上能量的期望有一致的界。** -/
theorem near_e4 {K : ℝ} (hK : 2 ≤ K) :
    ∃ X₀ : ℝ, ∀ (m : Md) (v : VB m.s) (η : ℝ) (mw : ℕ) (h : HΔ m.s), Un m v η mw h K → k4' v mw h ≤ K → X₀ ≤ m.s.ρ₀ → (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) < (m.s.L : ℝ) ^ (m.s.J + 1) →
      ∀ (p : Pos) (c C θ : ℝ), InsP v (e4 p) {⟨0, p⟩} c C θ → (∀ i, 16 * |p i| ≤ m.s.ρ₀) → ∫⁻ u, OW v (e4 p) u ∂m.P ≤ ENNReal.ofReal ((c + C * θ + 2 / v.g₀ * (6 * K)) * Zc v) := by
  obtain ⟨X₁, hX₁⟩ := prop_15_15 hK
  have hK0 : 0 < K := by linarith
  -- 区域的条件
  have t1 : Tendsto (fun X : ℝ => X ^ (0.7 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨X₂, hX₂⟩ := (t1.eventually_ge_atTop (8 * K + 8)).exists_forall_of_atTop
  refine ⟨max (max X₁ X₂) ((K ^ 2) ^ 4), fun m v η mw h U hk4 hρ hJt p c C θ I hpr => ?_⟩
  have hρ1 := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρ2 := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  obtain ⟨J, hJ, j1, j2, hV⟩ := hX₁ m v η mw h U hρ1 hJt
  have hL := U.hL
  have hL1 := m.s.L1
  have hZ := Zc_pos v
  have hg := v.g0
  have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ (by linarith)
  have hρK : (K ^ 2) ^ 4 ≤ (m.s.ρ₀ : ℝ) := (le_max_right _ _).trans hρ
  have hρ1 : (1 : ℝ) ≤ m.s.ρ₀ := (one_le_pow₀ hK1).trans hρK
  have hJ1 : 1 ≤ J := by
    by_contra hcon
    have hJ0 : J = 0 := by omega
    have a1 : (m.s.L : ℝ) ^ (J + 1) ≤ K ^ 2 := by
      rw [hJ0, zero_add, pow_one]; nlinarith
    have a2 : K ^ 2 ≤ (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) := by
      calc K ^ 2 = (K ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K ^ 2) ^ ((4 : ℝ) * 0.3) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
        _ = ((K ^ 2) ^ 4) ^ (0.3 : ℝ) := by rw [Real.rpow_mul (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hρK (by norm_num)
    linarith
  have hout : ∀ k, 2 * (|p k| + (r1 (m.lo J ∅) : ℕ) + 1) ≤ m.s.ρ₀ := fun k => by
    have b1 : ((r1 (m.lo J ∅) : ℕ) : ℝ) = 2 * (m.s.L : ℝ) ^ (J + 1) := by
      show ((2 * m.s.L ^ (J + 1) : ℕ) : ℝ) = _
      push_cast; rfl
    have b2 : (m.s.L : ℝ) ^ (J + 1) ≤ K * (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) := by
      rw [pow_succ, mul_comm]; exact mul_le_mul hL j1 (by positivity) hK0.le
    have b3 : (8 * K + 8) * (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) ≤ m.s.ρ₀ := by
      have b4 := mul_le_mul_of_nonneg_right (hX₂ _ hρ2) (by positivity : 0 ≤ (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ))
      rw [← Real.rpow_add (by linarith)] at b4
      norm_num at b4; linarith
    have b5 : (1 : ℝ) ≤ (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
    have b6 : 16 * |(p k : ℝ)| ≤ m.s.ρ₀ := by exact_mod_cast hpr k
    have b7 : 2 * (|(p k : ℝ)| + ((r1 (m.lo J ∅) : ℕ) : ℝ) + 1) ≤ m.s.ρ₀ := by rw [b1]; nlinarith
    exact_mod_cast b7
  have hk40 := k4_nonneg (v := v) (mw := mw) h
  have h1 := glo_e4 hJ hJ1 U.sm I hout (hV p hpr)
  have hc := I.c0; have hC := I.C0; have hθ := I.θ0
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 2 / v.g₀ * (6 * k4' v mw h * Zc v) ≤ 2 / v.g₀ * (6 * K * Zc v) := by gcongr
  nlinarith

end

end Md

section

variable {s : SD} {v : VB s}

/-- **区域族中能量的一致界。** -/
theorem fam_e4 (h : HΔ s) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (hN : 2 ≤ s.N) (I : InsD v) (cM : ℝ) {cu : ℝ} (hcu : 0 ≤ cu) :
    ∃ X₀ B : ℝ, 0 ≤ B ∧ ∀ (g : Gm s) (w : V0d v g), GmB g w cM cu → (g.ρ₀ : ℝ) ^ (0.76 : ℝ) < (s.L : ℝ) ^ (g.J + 1) → X₀ ≤ g.ρ₀ →
      ∀ p : Pos, (∀ i, 16 * |p i| ≤ g.ρ₀) → ∫⁻ φ, ENNReal.ofReal (e4 p φ) ∂(Md.gib w.vb) ≤ ENNReal.ofReal B := by
  obtain ⟨K, hK2, hK⟩ := fam_Un h S M hN cM hcu
  obtain ⟨X₀, hX₀⟩ := Md.near_e4 hK2
  obtain ⟨C, hC0, hC⟩ := I.insE
  have hg := v.g0
  have hθ := I.si.θ_pos
  refine ⟨X₀, C + C * I.θ + 2 / v.g₀ * (6 * K), by positivity, fun g w hB hJ hρ p hp => ?_⟩
  obtain ⟨c, hc, hI⟩ := hC p
  obtain ⟨k1, k2⟩ := hK g w hB
  have h1 := hX₀ g.md w.vb η mw (re_HΔ h g) k1 k2 hρ hJ p c C I.θ (hI g w) hp
  have hZ := Md.Zc_pos w.vb
  rw [Md.gib_lin _ (e4_meas p).ennreal_ofReal]
  have h2 : ∫⁻ u, Md.WW₀ g.md w.vb u * ENNReal.ofReal (e4 p (g.md.φ u)) ∂g.md.P = ∫⁻ u, Md.OW w.vb (e4 p) u ∂g.md.P := lintegral_congr fun u => mul_comm _ _
  rw [h2, ← ENNReal.ofReal_inv_of_pos hZ]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm _ (Md.Zc w.vb), ← mul_assoc, inv_mul_cancel₀ hZ.ne', one_mul]
  have : (w.vb).g₀ = v.g₀ := rfl
  rw [this]; linarith

end

end FC

end Flow

end ConformalPhi4
