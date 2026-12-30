/-
推论 15.11（对固定的最粗的场）：递推的迭代。
-/
import ConformalPhi4.EnL

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {W : ((s.alg b).C → Yc) → ℝ≥0∞} {z : Pos} {ρ₀ ρ ρ' : ℕ}

/-- 每一步的宽度。 -/
noncomputable def Dw (s : SD) (mw : ℕ) : ℕ := (140 + Cn s * mw) * s.L ^ (s.J + 1)

/-- 宽度的条件。 -/
structure SMw (v : VB s) (η : ℝ) (mw : ℕ) : Prop where
  m1 : 1 ≤ mw
  s1 : s1 s ≤ mw
  η0 : 0 < η
  h : 2 * v.A₀ * c4 s * (2 * η / lam s + (2 * η * qϱ s / lam s + (mw : ℝ)⁻¹ ^ 4 * s.ϱ ^ 4) * (s.L : ℝ) ^ 6) ≤ 1 / 4

/-- 收缩因子。 -/
noncomputable def θv (v : VB s) : ℝ := (Ca v + 1 / 2) / (1 + Ca v)

lemma Ca_ge (v : VB s) : 1 ≤ Ca v := by
  have h1 := cg_nonneg (0 : Sm) (K0 s); have h3 := lam_pos (s := s); have h5 := A0_nonneg v; have h7 := v.g0
  have : 0 ≤ 2 * cg 0 (K0 s) / lam s := by positivity
  have : 0 ≤ 256 * v.A₀ / v.g₀ := by positivity
  unfold Ca; linarith

lemma θv_pos (v : VB s) : 0 < θv v := by have := Ca_ge v; unfold θv; positivity
lemma θv_lt (v : VB s) : θv v < 1 := by have := Ca_ge v; unfold θv; rw [div_lt_one (by linarith)]; linarith

/-- 最粗的场的贡献。 -/
noncomputable def Bt (v : VB s) (b : Sm) (z : Pos) (ρ : ℕ) : ℝ := (cg 0 (K0 s) + 5 * 247 ^ 3 * (s.L : ℝ) ^ 3) * Bs (s := s) b z ρ + 2 * v.A₀ * c4 s * B4 (s := s) b z ρ

lemma Bt_nonneg : 0 ≤ Bt v b z ρ := by
  have h1 := cg_nonneg (0 : Sm) (K0 s); have h2 := A0_nonneg v; have h3 := c4_nonneg (s := s); have h4 := s.L0
  have h5 := Bs_nonneg (s := s) (b := b) (z := z) (ρ := ρ); have h6 := B4_nonneg (s := s) (b := b) (z := z) (ρ := ρ)
  unfold Bt; positivity

lemma Bt_mono (h : ρ ≤ ρ') : Bt v b z ρ ≤ Bt v b z ρ' := by
  have h1 := cg_nonneg (0 : Sm) (K0 s); have h2 := A0_nonneg v; have h3 := c4_nonneg (s := s); have h4 := s.L0
  have h5 := Bs_mono (s := s) (b := b) (z := z) h; have h6 := B4_mono (s := s) (b := b) (z := z) h
  unfold Bt; gcongr

lemma Dt_nonneg : 0 ≤ Dt s := by unfold Dt; split_ifs <;> positivity

lemma Vq_eq (v : VB s) : Vq v b W z ρ = aE b W z ρ + v.g₀ / 2 * eE b W z ρ + xE b W z ρ := rfl

lemma Vq_nonneg : 0 ≤ Vq v b W z ρ := by
  rw [Vq_eq]; have := v.g0
  exact add_nonneg (add_nonneg aE_nonneg (mul_nonneg (by positivity) eE_nonneg)) xE_nonneg

lemma Vq_mono (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) (hout : ∀ k, 2 * (|z k| + ρ' + 1) ≤ s.ρ₀) (h : ρ ≤ ρ') : Vq v b W z ρ ≤ Vq v b W z ρ' := by
  rw [Vq_eq, Vq_eq]; have hg := v.g0
  exact add_le_add (add_le_add (aE_mono hW h) (mul_le_mul_of_nonneg_left (eE_mono hW hle S hout h) (by positivity))) (xE_mono hW h)

/-- 一步的余项。 -/
noncomputable def Rr (v : VB s) (b : Sm) (W : ((s.alg b).C → Yc) → ℝ≥0∞) (z : Pos) (w η : ℝ) (ρ : ℕ) : ℝ :=
  (2 * nJ s ρ + Bt v b z ρ + Dt s + (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0)) * Z0 b W + 2 * v.A₀ * c4 s * Tt b W z w η ρ

/-- 一步的递推，四次的余项已拆开。 -/
theorem step2 (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (hout : ∀ k, 2 * (|z k| + (ρ₀ + Dw s mw : ℕ) + 1) ≤ s.ρ₀) :
    Vq v b W z ρ₀ ≤ θv v * Vq v b W z (ρ₀ + Dw s mw) + Rr v b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + Dw s mw) := by
  have hP1 : 1 ≤ (s.L : ℝ) ^ (s.J + 1) := one_le_pow₀ s.L1.le
  have hm1 : (1 : ℝ) ≤ mw := by exact_mod_cast M.m1
  have hle' : ∀ m : ℕ, m ≤ 140 → ρ₀ + (m + Cn s * mw) * s.L ^ (s.J + 1) ≤ ρ₀ + Dw s mw := fun m hm => by
    unfold Dw; gcongr
  have hout1 : ∀ r : ℕ, r ≤ ρ₀ + Dw s mw → ∀ k, 2 * (|z k| + r + 1) ≤ (s.ρ₀ : ℤ) := fun r hr k => le_trans (by
    have : (r : ℤ) ≤ (ρ₀ + Dw s mw : ℕ) := by exact_mod_cast hr
    linarith) (hout k)
  obtain ⟨K, hw, R, I⟩ := ex_K z ρ₀ mw M.m1 (hout1 _ (hle' 13 (by norm_num)))
  have hsw : s1 s * (s.L : ℝ) ^ s.J ≤ K.w := by
    rw [hw]
    have h1 : (s.L : ℝ) ^ s.J ≤ (s.L : ℝ) ^ (s.J + 1) := pw1 s (Nat.le_succ _)
    exact mul_le_mul M.s1 h1 s.t0.le (by linarith)
  set ρ' := ρ₀ + (139 + Cn s * mw) * s.L ^ (s.J + 1) with hρ'
  have e1 : ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1) + 126 * s.L ^ (s.J + 1) ≤ ρ' := le_of_eq (by rw [hρ']; ring)
  have e2 : ρ' + s.L ^ (s.J + 1) ≤ ρ₀ + Dw s mw := le_of_eq (by rw [hρ', Dw]; ring)
  have h12 : ρ' ≤ ρ₀ + Dw s mw := hle' 139 (by norm_num)
  have T := step (b := b) hW hle S hsw R I e1 (hout1 _ h12)
  set w : ℝ := mw * (s.L : ℝ) ^ (s.J + 1) with hwd
  have hw0 : 0 < w := by positivity
  rw [hw] at T
  have T4 := T4_split (b := b) (z := z) hW hw0 M.η0.le e2
  set ρ2 := ρ₀ + Dw s mw
  have hZ := (Z0_pos b hW).le
  have hA := A0_nonneg v; have hc4 := c4_nonneg (s := s); have hl := lam_pos (s := s); have hq := qϱ_pos (s := s); have hϱ := s.ϱ1; have hL := s.L0; have hg := v.g0
  have hη := M.η0
  have hδ : 0 ≤ Fr W ∅ 0 - Fr (v.W0 b) ∅ 0 := sub_nonneg.2 (Fr_anti hW (v.W0_wt b) hle _ _)
  have a1 := Vq_mono (b := b) (z := z) hW hle S hout h12
  have a2 := nJ_mono (s := s) h12
  have a3 := Bt_mono (v := v) (b := b) (z := z) h12
  have hCa := Ca_ge v
  have hD := Dt_nonneg (s := s)
  set δ := Fr W ∅ 0 - Fr (v.W0 b) ∅ 0
  set Λ := 2 * v.A₀ * c4 s with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set X := xE b W z ρ2
  have hX : 0 ≤ X := xE_nonneg
  have hE : 0 ≤ eE b W z ρ2 := eE_nonneg
  have haE : 0 ≤ aE b W z ρ2 := aE_nonneg
  have hn := nJ_nonneg (s := s) ρ2
  have hTt : 0 ≤ Tt b W z w η ρ2 := integral_nonneg fun σ => sE_nonneg _ (f4t_nonneg hw0.le) σ
  -- 四次的余项
  have hwi : w⁻¹ ^ 4 ≤ (mw : ℝ)⁻¹ ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) ?_) 4
    rw [hwd]; exact le_mul_of_one_le_right (by linarith) hP1
  set q1 := 2 * η / lam s with hq1
  set q2 := 2 * η * qϱ s / lam s + (mw : ℝ)⁻¹ ^ 4 * s.ϱ ^ 4 with hq2
  have hq1' : 0 ≤ q1 := by positivity
  have hq2' : 0 ≤ q2 := by positivity
  have hT4 : FC.T4 (s := s) b W z w ρ' ≤ q1 * aE b W z ρ2 + q2 * ((s.L : ℝ) ^ 6 * X + nJ s ρ2 * Z0 b W) + Tt b W z w η ρ2 := by
    refine T4.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg (by positivity) hX) (mul_nonneg hn hZ)))) le_rfl)
    rw [hq2]; gcongr
  have hM : Λ * (q1 + q2 * (s.L : ℝ) ^ 6) ≤ 1 / 4 := M.h
  have hq2L : 0 ≤ q2 * (s.L : ℝ) ^ 6 := by positivity
  have c1 : Λ * q1 ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hΛ0) hM
  have c2 : Λ * (q2 * (s.L : ℝ) ^ 6) ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hΛ0) hM
  have c3 : Λ * q2 ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hq2' (one_le_pow₀ s.L1.le)) hΛ0) c2
  have hnZ : 0 ≤ nJ s ρ2 * Z0 b W := mul_nonneg hn hZ
  have d1 : Λ * FC.T4 (s := s) b W z w ρ' ≤ 1 / 4 * aE b W z ρ2 + 1 / 4 * X + 1 / 4 * (nJ s ρ2 * Z0 b W) + Λ * Tt b W z w η ρ2 := by
    refine (mul_le_mul_of_nonneg_left hT4 hΛ0).trans ?_
    have k1 := mul_le_mul_of_nonneg_right c1 haE
    have k2 := mul_le_mul_of_nonneg_right c2 hX
    have k3 := mul_le_mul_of_nonneg_right c3 hnZ
    calc _ = Λ * q1 * aE b W z ρ2 + Λ * (q2 * (s.L : ℝ) ^ 6) * X + Λ * q2 * (nJ s ρ2 * Z0 b W) + Λ * Tt b W z w η ρ2 := by ring
      _ ≤ _ := by linarith
  have e3 : Rq (v := v) b W z w ρ' δ = (nJ s ρ' + Bt v b z ρ' + Dt s + δ) * Z0 b W + Λ * FC.T4 (s := s) b W z w ρ' := by unfold Rq Bt; rw [hΛ]; ring
  have d2 : (nJ s ρ' + Bt v b z ρ' + Dt s + δ) * Z0 b W ≤ (nJ s ρ2 + Bt v b z ρ2 + Dt s + δ) * Z0 b W := mul_le_mul_of_nonneg_right (by linarith) hZ
  have hV : Vq v b W z ρ2 = aE b W z ρ2 + v.g₀ / 2 * eE b W z ρ2 + X := Vq_eq v
  have hgE : 0 ≤ v.g₀ / 2 * eE b W z ρ2 := by positivity
  have d3 : (1 + Ca v) * Vq v b W z ρ₀ ≤ (Ca v + 1 / 2) * Vq v b W z ρ2 + Rr v b W z w η ρ2 := by
    have k1 : (Ca v + 1 / 4) * Vq v b W z ρ' ≤ (Ca v + 1 / 4) * Vq v b W z ρ2 := mul_le_mul_of_nonneg_left a1 (by linarith)
    have k2 : 1 / 4 * aE b W z ρ2 + 1 / 4 * X ≤ 1 / 4 * Vq v b W z ρ2 := by rw [hV]; linarith
    rw [e3] at T
    have k3 : Rr v b W z w η ρ2 = (nJ s ρ2 + Bt v b z ρ2 + Dt s + δ) * Z0 b W + nJ s ρ2 * Z0 b W + Λ * Tt b W z w η ρ2 := by unfold Rr; ring
    rw [k3]
    linarith
  have hR : 0 ≤ Rr v b W z w η ρ2 := by
    have := Bt_nonneg (v := v) (b := b) (z := z) (ρ := ρ2)
    exact add_nonneg (mul_nonneg (by positivity) hZ) (mul_nonneg hΛ0 hTt)
  have hpos : 0 < 1 + Ca v := by linarith
  have d4 : Vq v b W z ρ₀ ≤ ((Ca v + 1 / 2) * Vq v b W z ρ2 + Rr v b W z w η ρ2) / (1 + Ca v) := by rw [le_div_iff₀ hpos, mul_comm]; exact d3
  refine d4.trans ?_
  rw [add_div, θv, div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_self hR (by linarith))

/-- **推论 15.11**，对固定的最粗的场。 -/
theorem iter (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) : ∀ (n ρ₀ : ℕ), (∀ k, 2 * (|z k| + (ρ₀ + n * Dw s mw : ℕ) + 1) ≤ s.ρ₀) →
    Vq v b W z ρ₀ ≤ θv v ^ n * Vq v b W z (ρ₀ + n * Dw s mw) + ∑ i ∈ Finset.range n, θv v ^ i * Rr v b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + (i + 1) * Dw s mw)
  | 0, ρ₀, _ => by simp
  | n + 1, ρ₀, hout => by
    have h1 := iter hW hle S M n ρ₀ fun k => le_trans (by
      have : ((ρ₀ + n * Dw s mw : ℕ) : ℤ) ≤ (ρ₀ + (n + 1) * Dw s mw : ℕ) := by
        exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) ρ₀
      linarith) (hout k)
    have e : ρ₀ + (n + 1) * Dw s mw = ρ₀ + n * Dw s mw + Dw s mw := by ring
    have h2 := step2 (b := b) (z := z) (ρ₀ := ρ₀ + n * Dw s mw) hW hle S M (by rw [← e]; exact hout)
    rw [Finset.sum_range_succ, e]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (θv_pos v).le n)
    calc _ ≤ _ := h1
      _ ≤ θv v ^ n * (θv v * Vq v b W z (ρ₀ + n * Dw s mw + Dw s mw) + Rr v b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + n * Dw s mw + Dw s mw)) + _ := add_le_add h3 le_rfl
      _ = _ := by rw [pow_succ]; ring

end

end FC

end Flow

end ConformalPhi4
