/-
参数固定、区域变大的一族模型：同一个 `K` 适用于全部区域。
-/
import ConformalPhi4.FamC

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

section

variable {s : SD} {v : VB s}

variable (v) in
/-- 粗界里的常数。 -/
noncomputable def ccr (cu : ℝ) : ℝ := Real.log 2 + (cu + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀)) + 6 * v.β

lemma ccr_nonneg (S : SM v) {cu : ℝ} (h1 : 0 ≤ cu) : 0 ≤ ccr v cu := by
  have h2 := A0_nonneg v; have h3 := v.g0
  have h4 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  have h5 : 0 ≤ v.β := v.se.β_nonneg
  unfold ccr; positivity

lemma Cb_low {g : Gm s} (w : V0d v g) (S : SM v) {cu : ℝ} (hcu : w.cV ≤ cu) (J : ℕ) :
    Cb (w.vb.low J ∅) ≤ (((J : ℝ) + 1) * (((g.md.lo J ∅).Cl.card : ℕ) : ℝ)) * ccr v cu := by
  have h1 := w.cV0; have h2 := A0_nonneg v; have h3 := v.g0
  have h4 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  have h5 : 0 ≤ v.β := v.se.β_nonneg
  have e : Cb (w.vb.low J ∅) = ((J : ℝ) * (((g.md.lo J ∅).Cl.card : ℕ) : ℝ)) * Real.log 2 + (((g.md.lo J ∅).Cl.card : ℕ) : ℝ) * (w.cV + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀)) + (((g.md.lo J ∅).Cl.card : ℕ) : ℝ) * (6 * v.β) := rfl
  rw [e]
  have hc : (0 : ℝ) ≤ (((g.md.lo J ∅).Cl.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h6 : 0 ≤ w.cV + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀) := by positivity
  generalize (((g.md.lo J ∅).Cl.card : ℕ) : ℝ) = n at hc ⊢
  unfold ccr
  have a1 : 0 ≤ n * Real.log 2 := by positivity
  have a2 : 0 ≤ (J : ℝ) * n * (w.cV + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀)) := by positivity
  have a3 : 0 ≤ (J : ℝ) * n * (6 * v.β) := by positivity
  have a4 : (((J : ℝ) + 1) * n) * w.cV ≤ (((J : ℝ) + 1) * n) * cu := mul_le_mul_of_nonneg_left hcu (by positivity)
  nlinarith

/-- **一致的数值前提。** -/
theorem fam_Un (h : HΔ s) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (hN : 2 ≤ s.N) (cM : ℝ) {cu : ℝ} (hcu : 0 ≤ cu) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (g : Gm s) (w : V0d v g), GmB g w cM cu → Md.Un g.md w.vb η mw (re_HΔ h g) K ∧ Md.k4' w.vb mw (re_HΔ h g) ≤ K := by
  by_cases hex : ∃ (g : Gm s) (w : V0d v g), GmB g w cM cu
  swap
  · exact ⟨2, le_rfl, fun g w B => absurd ⟨g, w, B⟩ hex⟩
  obtain ⟨g₀, w₀, B₀⟩ := hex
  have hc := B₀.cM0
  have hcr := ccr_nonneg S hcu
  have hθ1 : θv v < 1 := θv_lt v
  set f : Fin 16 → ℝ := ![Real.log 2 + (3 * cM) ^ 3 * (cu + cu * (1 + Md.c4g s)), (3 * cM) ^ 3 * ccr v cu + 1, (3 * cM) ^ 3,
    Md.Ks w₀.vb mw (re_HΔ h g₀), c0 s * (36 * Cdec s h (s.N + 5)), (s.D.lam0 s.L (s.N + 2))⁻¹, nw (s.N + 2),
    Cg6 (a := (2 * (c0 s * (36 * Cdec s h (s.N + 5))))⁻¹) (inv_pos.2 (mul_pos two_pos (Md.Cbg_pos (m := g₀.md) (re_HΔ h g₀)))), Cg6 (s.D.lam0_pos s.odd.pos (s.N + 2)),
    c0 s, s.L, Cdec s h (s.N + 5), 140 + Cn s * mw, η⁻¹, (1 - θv v)⁻¹, Md.k4' w₀.vb mw (re_HΔ h g₀)] with hf
  set K := 2 + ∑ i, |f i| with hKd
  have hK : ∀ i, f i ≤ K := fun i => by
    have := Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (f i)
    linarith
  have hK2 : 2 ≤ K := by have : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
                         linarith
  refine ⟨K, hK2, fun g w B => ⟨?_, ?_⟩⟩
  · have hρ : (1 : ℝ) ≤ g.ρ₀ := by exact_mod_cast B.ρ1
    have hρ3 : (1 : ℝ) ≤ (g.ρ₀ : ℝ) ^ 3 := one_le_pow₀ hρ
    have hρ4 : (1 : ℝ) ≤ (g.ρ₀ : ℝ) ^ 4 := one_le_pow₀ hρ
    have hl2 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    exact
    { K2 := hK2
      sm := re_SM w S
      M := re_SMw w M
      hN := hN
      hR := B.hR
      hℓ := by
        refine (B.Z_lo hcu).trans ?_
        have h1 : Real.log 2 + (3 * cM) ^ 3 * (cu + cu * (1 + Md.c4g s)) ≤ K := hK 0
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (g.ρ₀ : ℝ) ^ 3)
        have h3 := mul_le_mul_of_nonneg_left hρ3 hl2
        show _ ≤ K * (g.ρ₀ : ℝ) ^ 3
        nlinarith
      hCr := fun J hJ => by
        have h1 : (3 * cM) ^ 3 * ccr v cu + 1 ≤ K := hK 1
        have h2 := (Cb_low w S B.cVu J).trans (mul_le_mul_of_nonneg_right (B.Cl_J hJ) hcr)
        have h3 : (J : ℝ) ≤ g.ρ₀ := by
          have a1 := B.J1
          have a2 : (J : ℝ) ≤ g.J := by exact_mod_cast hJ
          have a3 : (0 : ℝ) ≤ g.J := Nat.cast_nonneg _
          nlinarith
        have h4 : (J : ℝ) * (g.ρ₀ : ℝ) ^ 3 ≤ (g.ρ₀ : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (g.ρ₀ : ℝ) ^ 3); nlinarith
        show Cb (w.vb.low J ∅) + (J : ℝ) * (g.ρ₀ : ℝ) ^ 3 ≤ K * (g.ρ₀ : ℝ) ^ 4
        have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (g.ρ₀ : ℝ) ^ 4)
        nlinarith
      hCl := by
        have h1 : (3 * cM) ^ 3 ≤ K := hK 2
        have h2 := B.Cl_J le_rfl
        have h3 : ((g.md.s.Cl.card : ℕ) : ℝ) ≤ ((g.J : ℝ) + 1) * (((g.md.lo g.J ∅).Cl.card : ℕ) : ℝ) := by
          have e : (((g.md.lo g.J ∅).Cl.card : ℕ) : ℝ) = ((g.md.s.Cl.card : ℕ) : ℝ) := rfl
          rw [e]
          have a1 : (0 : ℝ) ≤ ((g.md.s.Cl.card : ℕ) : ℝ) := Nat.cast_nonneg _
          have a3 : (0 : ℝ) ≤ g.J := Nat.cast_nonneg _
          nlinarith
        exact (h3.trans h2).trans (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (g.ρ₀ : ℝ) ^ 4))
      hKs := (re_Ks w w₀ mw h).le.trans (hK 3)
      hCbg := hK 4
      hlam := hK 5
      hnw := hK 6
      hg1 := hK 7
      hg2 := hK 8
      hc0 := hK 9
      hL := hK 10
      hCd := hK 11
      hCn := hK 12
      hη := hK 13
      hθ := by
        rw [re_θ]
        have h1 : (1 - θv v)⁻¹ ≤ K := hK 14
        have h2 : 0 < 1 - θv v := by linarith
        have h3 : 1 / K ≤ 1 - θv v := by rw [one_div]; exact inv_le_of_inv_le₀ h2 h1
        linarith }
  · rw [re_k4 w w₀ mw h]; exact hK 15

end

end FC

end Flow

end ConformalPhi4
