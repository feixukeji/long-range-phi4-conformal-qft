/-
命题 15.15：自举，数值的代入，II。
-/
import ConformalPhi4.Boot

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster NumB

/-- 尺度的选取。 -/
lemma ex_J {L : ℕ} (hL : 1 < (L : ℝ)) {y : ℝ} (hy : 1 ≤ y) : ∃ J : ℕ, (L : ℝ) ^ J ≤ y ∧ y < (L : ℝ) ^ (J + 1) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hy hL
  exact ⟨n, h1, h2⟩

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {η : ℝ} {mw : ℕ} {h : HΔ m.s} {K : ℝ} (U : Un m v η mw h K) (F : NF K (m.s.ρ₀ : ℝ)) {J J' : ℕ} {Λ : ℝ}

include U F in
/-- 尺度的下界的后果。 -/
lemma t_lo {j : ℝ} (hJ : (m.s.ρ₀ : ℝ) ^ j < (m.s.L : ℝ) ^ (J + 1)) : (m.s.ρ₀ : ℝ) ^ (7 * j) ≤ K ^ 7 * ((m.s.L : ℝ) ^ J) ^ 7 ∧ (m.s.ρ₀ : ℝ) ^ (4 * j) ≤ K * (η * ww m J mw ^ 4) := by
  have h1 := F.f1
  set X := (m.s.ρ₀ : ℝ) with hX
  have hX0 : 0 < X := by linarith
  have hK := U.K2
  have hL := U.hL; have hL0 := m.s.L0
  have hη := U.M.η0
  constructor
  · have h2 : X ^ j ≤ K * (m.s.L : ℝ) ^ J := by
      refine hJ.le.trans ?_
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hL (by positivity)
    calc X ^ (7 * j) = (X ^ j) ^ 7 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; norm_num; ring
      _ ≤ (K * (m.s.L : ℝ) ^ J) ^ 7 := pow_le_pow_left₀ (by positivity) h2 7
      _ = _ := by ring
  · have h2 : X ^ j ≤ ww m J mw := by
      refine hJ.le.trans ?_
      have : (1 : ℝ) ≤ mw := by exact_mod_cast U.M.m1
      unfold ww; exact le_mul_of_one_le_left (by positivity) this
    have h3 : 1 ≤ K * η := by
      have := mul_le_mul_of_nonneg_right U.hη hη.le
      rwa [inv_mul_cancel₀ hη.ne'] at this
    calc X ^ (4 * j) = (X ^ j) ^ 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; norm_num; ring
      _ ≤ ww m J mw ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ ≤ (K * η) * ww m J mw ^ 4 := le_mul_of_one_le_left (by positivity) h3
      _ = _ := by ring

include U F in
/-- Gauss 余项。 -/
lemma G_le : K * (m.s.ρ₀ : ℝ) ^ 4 * Gb v h ((m.s.ρ₀ : ℝ) ^ 2) ≤ Real.exp (-(m.s.ρ₀ : ℝ)) / 2 ∧ K * (m.s.ρ₀ : ℝ) ^ 4 * Gω v ((m.s.ρ₀ : ℝ) ^ 2) ≤ Real.exp (-(m.s.ρ₀ : ℝ)) / 2 := by
  have h1 := F.f1
  set X := (m.s.ρ₀ : ℝ) with hX
  have hX0 : 0 < X := by linarith
  have hK := U.K2; have hK0 : 0 < K := by linarith
  have hZ := Zc_pos v
  have hn := nw_pos (m.s.N + 2); have hnK := U.hnw
  have hl := m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)
  have g1 := Cg6_pos (inv_pos.2 (mul_pos two_pos (Cbg_pos h))); have g2 := Cg6_pos (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2))
  have g1K := U.hg1; have g2K := U.hg2
  have hb := Cbg_pos h
  have e1 : 2 / Zc v ≤ Real.exp (K * X ^ 3) := by
    have := (Real.log_le_iff_le_exp (by positivity)).1 U.hℓ
    exact this
  have e2 : Real.exp (-((2 * Cbg h)⁻¹ * (X ^ 2) ^ 2 / 2)) ≤ Real.exp (-(X ^ 4 / (4 * K))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : (2 * K)⁻¹ ≤ (2 * Cbg h)⁻¹ := inv_anti₀ (by positivity) (by linarith [U.hCbg])
    calc X ^ 4 / (4 * K) = (2 * K)⁻¹ * (X ^ 2) ^ 2 / 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have hlK : K⁻¹ ≤ m.s.D.lam0 m.s.L (m.s.N + 2) := inv_le_of_inv_le₀ hl U.hlam
  have e3 : Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * (X ^ 2) ^ 2 / 2)) ≤ Real.exp (-(X ^ 4 / (4 * K))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc X ^ 4 / (4 * K) ≤ X ^ 4 / (2 * K) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = K⁻¹ * (X ^ 2) ^ 2 / 2 := by field_simp
      _ ≤ _ := by gcongr
  have hG := F.G
  have p1 : 0 ≤ K * X ^ 4 := by positivity
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ p1) hG
    unfold Gb
    calc _ ≤ 2 * K * Real.exp (K * X ^ 3) * Real.exp (-(X ^ 4 / (4 * K))) := by gcongr
      _ ≤ _ := by
        have : 2 * K ≤ 4 * K ^ 2 := by nlinarith
        gcongr
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ p1) hG
    unfold Gω
    have e4 : 2 * nw (m.s.N + 2) / Zc v ≤ K * Real.exp (K * X ^ 3) := by
      calc 2 * nw (m.s.N + 2) / Zc v = nw (m.s.N + 2) * (2 / Zc v) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * K * (K * Real.exp (K * X ^ 3)) * Real.exp (-(X ^ 4 / (4 * K))) := by gcongr
      _ = 2 * K ^ 2 * Real.exp (K * X ^ 3) * Real.exp (-(X ^ 4 / (4 * K))) := by ring
      _ ≤ _ := by gcongr; linarith

/-- 平方根。 -/
lemma sq_T {X a : ℝ} (hX : 0 ≤ X) : (X ^ a) ^ 2 = X ^ (2 * a) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; congr 1; norm_num; ring

include U F in
/-- **初始一步**，`j = 0.76`。 -/
theorem st0 (hJt : J ≤ m.s.J) (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) (hJ2 : (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) < (m.s.L : ℝ) ^ (J + 1)) :
    m.Tls J ∅ (m.WW₀ v) (ww m J mw) η (12 * UU m) (Real.exp (-(m.s.ρ₀ : ℝ))) (Real.exp (-(m.s.ρ₀ : ℝ))) := by
  have h1 := F.f1
  have hK := U.K2; have hK0 : 0 < K := by linarith
  obtain ⟨t1, t2⟩ := t_lo U F hJ2
  obtain ⟨g1, g2⟩ := G_le U F
  have hc := (cnd_st U F hJt hJ 11 le_rfl).2
  have hP0 := F.P0; have hT0a := F.T0a; have hT0b := F.T0b
  have hCl := U.hCl; have hℓ := U.hℓ
  have hlam := U.hlam; have hnK := U.hnw; have hCb := U.hCbg
  have hX0 : 0 < (m.s.ρ₀ : ℝ) := by linarith
  set X := (m.s.ρ₀ : ℝ) with hX
  have hZ := Zc_pos v
  have hn := nw_pos (m.s.N + 2)
  have hl := m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)
  have hb := Cbg_pos h
  have hX8 : (X ^ 2) ^ 4 = X ^ 8 := by ring
  have e0 : (X ^ (1.51 : ℝ)) ^ 2 = X ^ (3.02 : ℝ) := by rw [sq_T hX0.le]; norm_num
  have e1 : 2 / Zc v ≤ Real.exp (K * X ^ 3) := (Real.log_le_iff_le_exp (by positivity)).1 hℓ
  have hexp := Real.exp_pos (K * X ^ 3)
  have p32 : 0 < X ^ (3.02 : ℝ) := by positivity
  have hKX : 1 ≤ K * X ^ 4 := by
    have : 1 ≤ X ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  set Q := X ^ 8 * (2 * K * Real.exp (K * X ^ 3) * Real.exp (-(X ^ (3.02 : ℝ) / (2 * K)))) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have q1 : X ^ 8 * (2 / Zc v * Real.exp (-((2 * Cbg h)⁻¹ * X ^ (3.02 : ℝ)))) ≤ Q := by
    have a1 : (2 * K)⁻¹ ≤ (2 * Cbg h)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have a2 : Real.exp (-((2 * Cbg h)⁻¹ * X ^ (3.02 : ℝ))) ≤ Real.exp (-(X ^ (3.02 : ℝ) / (2 * K))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc X ^ (3.02 : ℝ) / (2 * K) = (2 * K)⁻¹ * X ^ (3.02 : ℝ) := by ring
        _ ≤ _ := by gcongr
    have a3 : 2 / Zc v ≤ 2 * K * Real.exp (K * X ^ 3) := e1.trans (le_mul_of_one_le_left hexp.le (by linarith))
    rw [hQ]; gcongr
  have q2 : X ^ 8 * (2 * nw (m.s.N + 2) / Zc v * Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * X ^ (3.02 : ℝ)))) ≤ Q := by
    have hlK : K⁻¹ ≤ m.s.D.lam0 m.s.L (m.s.N + 2) := inv_le_of_inv_le₀ hl hlam
    have a2 : Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * X ^ (3.02 : ℝ))) ≤ Real.exp (-(X ^ (3.02 : ℝ) / (2 * K))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc X ^ (3.02 : ℝ) / (2 * K) ≤ X ^ (3.02 : ℝ) / K := div_le_div_of_nonneg_left p32.le hK0 (by linarith)
        _ = K⁻¹ * X ^ (3.02 : ℝ) := by ring
        _ ≤ _ := by gcongr
    have a3 : 2 * nw (m.s.N + 2) / Zc v ≤ 2 * K * Real.exp (K * X ^ 3) := by
      calc 2 * nw (m.s.N + 2) / Zc v = nw (m.s.N + 2) * (2 / Zc v) := by ring
        _ ≤ K * Real.exp (K * X ^ 3) := by gcongr
        _ ≤ _ := by nlinarith
    rw [hQ]; gcongr
  have hgω : 0 ≤ Gω v (X ^ 2) := by have := Cg6_pos (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)); unfold Gω; positivity
  have hgb : 0 ≤ Gb v h (X ^ 2) := by have := Cg6_pos (inv_pos.2 (mul_pos two_pos (Cbg_pos h))); unfold Gb; positivity
  refine tls0 (T := X ^ (1.51 : ℝ)) (M := X ^ 2) hJt U.M.m1 U.M.η0.le h hc (by positivity) (by positivity) (Real.exp_pos _).le ?_ ?_ ?_ ?_
  · rw [e0]
    have a1 : K ^ 7 * X ^ (3.02 : ℝ) ≤ K ^ 7 * ((m.s.L : ℝ) ^ J) ^ 7 := hT0b.trans (by rw [show (5.32 : ℝ) = 7 * 0.76 by norm_num]; exact t1)
    exact le_of_mul_le_mul_left a1 (by positivity)
  · rw [e0]
    have a1 : K * X ^ (3.02 : ℝ) ≤ K * (η * ww m J mw ^ 4) := hT0a.trans (by rw [show (3.04 : ℝ) = 4 * 0.76 by norm_num]; exact t2)
    exact le_of_mul_le_mul_left a1 hK0
  · rw [e0, hX8]
    have a1 : Q ≤ K * X ^ 4 * Q := le_mul_of_one_le_left hQ0 hKX
    have a2 : Gb v h (X ^ 2) ≤ K * X ^ 4 * Gb v h (X ^ 2) := le_mul_of_one_le_left hgb hKX
    linarith
  · rw [e0, hX8]
    have a0 : 0 ≤ X ^ 8 * (2 * nw (m.s.N + 2) / Zc v * Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * X ^ (3.02 : ℝ)))) + Gω v (X ^ 2) := by positivity
    calc _ ≤ K * X ^ 4 * (X ^ 8 * (2 * nw (m.s.N + 2) / Zc v * Real.exp (-(m.s.D.lam0 m.s.L (m.s.N + 2) * X ^ (3.02 : ℝ)))) + Gω v (X ^ 2)) := mul_le_mul_of_nonneg_right hCl a0
      _ ≤ K * X ^ 4 * (Q + Gω v (X ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by rw [mul_add]; linarith

end

end Md

end FC

end Flow

end ConformalPhi4
