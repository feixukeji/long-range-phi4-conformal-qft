/-
对固定的最粗的场：`V` 的粗界，以及推论 15.11 的右边写成显式的量。
-/
import ConformalPhi4.EnR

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

/-- 自由能的下界，不提截断函数。 -/
lemma Fr_lo (S : SM v) (hout : ∀ k, 2 * (|z k| + ρ + 1) ≤ s.ρ₀) (K : SD.Cut s) (σ : (s.alg b).C → Yc) :
    v.g₀ / 2 * ee b K (InR s.L z ρ) σ ≤ F0 b K (v.W0 b) σ + Cb v := by
  have hz : ‖(fun k => (z k : ℝ) : E3)‖ ≤ s.Mc := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    have h1 := hout k; have h2 := s.hM; have h3 := s.hMc
    have h4 := abs_nonneg (z k)
    have : |z k| ≤ (s.Mc : ℤ) := by omega
    exact_mod_cast this
  set K' : SD.Cut s := K1 s _ hz (max ((s.L : ℝ) ^ (s.J + 1)) (s1 s * (s.L : ℝ) ^ s.J)) (le_max_left _ _) with hK
  have H : EH v K' := ⟨S.N1, S.Am0, le_max_right _ _, S.hC⟩
  have R : Rgn K' z ρ := ⟨fun _ => rfl, by
    have := pwp s
    show -(10 * (s.L : ℝ) ^ (s.J + 1) + 2) + 6 * (s.L : ℝ) ^ (s.J + 1) ≤ ρ
    have h2 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    linarith, hout⟩
  have h := Fr_lower b H R σ
  rw [ee_K (K := K') (K' := K), Ef_K (K := K') (K' := K)] at h
  exact h

/-- 坏块数的粗界。 -/
lemma xR_crude (hout : ∀ k, 2 * (|z k| + ρ + 1) ≤ s.ρ₀) (K : SD.Cut s) (σ : (s.alg b).C → Yc) : (xR (St b K) σ z ρ : ℝ) ≤ s.J * (s.ρ₀ : ℝ) ^ 3 := by
  have h0 : 0 ≤ s.ρ₀ := by have := hout 0; have := abs_nonneg (z 0); omega
  have h1 : ∀ j ∈ Finset.Icc 1 s.J, ((XB (St b K) σ z ρ j).card : ℝ) ≤ (s.ρ₀ : ℝ) ^ 3 := fun j _ => by
    have h2 : (XB (St b K) σ z ρ j).card ≤ (Fintype.piFinset fun k => Finset.Icc (-(|z k| + ρ)) (|z k| + ρ)).card := (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    have h3 : ((Fintype.piFinset fun k : Fin 3 => Finset.Icc (-(|z k| + ρ)) (|z k| + ρ)).card : ℝ) ≤ (s.ρ₀ : ℝ) ^ 3 := by
      rw [Fintype.card_piFinset]; push_cast
      calc ∏ k : Fin 3, ((Finset.Icc (-(|z k| + (ρ : ℤ))) (|z k| + ρ)).card : ℝ) ≤ ∏ _k : Fin 3, (s.ρ₀ : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun k _ => ?_
            rw [Int.card_Icc]
            have h4 : ((|z k| + (ρ : ℤ) + 1 - -(|z k| + ρ)).toNat : ℤ) ≤ s.ρ₀ := by
              have := hout k; have := abs_nonneg (z k); omega
            exact_mod_cast h4
        _ = _ := by rw [Finset.prod_const]; rfl
    exact le_trans (by exact_mod_cast h2) h3
  have e : (xR (St b K) σ z ρ : ℝ) = ∑ j ∈ Finset.Icc 1 s.J, ((XB (St b K) σ z ρ j).card : ℝ) := by rw [xR]; push_cast; rfl
  rw [e]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Nat.card_Icc, nsmul_eq_mul]; congr 1

/-- 粗界的常数。 -/
noncomputable def Cr (v : VB s) : ℝ := Cb v + s.J * (s.ρ₀ : ℝ) ^ 3

/-- **粗界。** -/
theorem Vq_crude (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) (hout : ∀ k, 2 * (|z k| + ρ + 1) ≤ s.ρ₀) :
    Vq v b W z ρ ≤ Z0 b W * Fr W ∅ 0 + Cr v * Z0 b W := by
  have := νW_fin b hW
  obtain ⟨i1, i2, h1⟩ := chain (b := b) (K := K0 s) hW
  have i3 := (ee_i (b := b) hW hle S hout (K0 s)).const_mul (v.g₀ / 2)
  have h2 : aE b W z ρ ≤ ∫ σ, hh b (K0 s) W (fun _ => True) σ ∂(νW b W) := integral_mono (hh_ν hW _) i1 fun σ => hh_mono hW (fun _ _ => trivial) σ
  have h3 : v.g₀ / 2 * eE b W z ρ ≤ ∫ σ, F0 b (K0 s) W σ ∂(νW b W) + Cb v * Z0 b W := by
    rw [eE, ← integral_const_mul, ← const_ν, ← integral_add i2 (integrable_const _)]
    refine integral_mono i3 (i2.add (integrable_const _)) fun σ => ?_
    have a1 := Fr_lo (b := b) S hout (K0 s) σ
    have a2 := F0V_le (b := b) (K := K0 s) hW hle σ
    show v.g₀ / 2 * ee b (K0 s) (InR s.L z ρ) σ ≤ F0 b (K0 s) W σ + Cb v
    linarith
  have h4 : xE b W z ρ ≤ s.J * (s.ρ₀ : ℝ) ^ 3 * Z0 b W := by
    rw [xE, ← const_ν]
    exact integral_mono (xR_ν hW _ _) (integrable_const _) fun σ => xR_crude hout (K0 s) σ
  rw [Vq_eq, Cr]
  linarith

variable (b W z) in
/-- 噪声的尾项，对全部胞腔求和。 -/
noncomputable def TA (w η : ℝ) (ρ : ℕ) : ℝ := ∑ c ∈ Finset.univ.filter (fun c : (s.alg b).C => InR s.L z ρ c.1), ∫ σ, f4t b w η c (σ c) ∂(νW b W)

lemma f4t_ν (hW : Wt W) (w η : ℝ) (c : (s.alg b).C) : Integrable (fun σ => f4t b w η c (σ c)) (νW b W) :=
  (integrable_comp_eval (μ := fun _ : (s.alg b).C => γY) (i := c) (f4t_int w η c)).mono_measure (νW_le b hW)

lemma Tt_TA (hW : Wt W) {w η : ℝ} (hw : 0 ≤ w) (h : ρ ≤ ρ') : Tt b W z w η ρ ≤ TA b W z w η ρ' := by
  rw [Tt, TA, ← integral_finsetSum _ fun c _ => f4t_ν hW w η c]
  refine integral_mono (sE_ν hW _ fun c => f4t_int w η c) (integrable_finsetSum _ fun c _ => f4t_ν hW w η c) fun σ => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => f4t_nonneg hw _ _
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, InR_mono h (Finset.mem_filter.1 hc).2⟩

/-- `1/(1-θ)`。 -/
noncomputable def Θv (v : VB s) : ℝ := (1 - θv v)⁻¹

lemma Θv_pos (v : VB s) : 0 < Θv v := inv_pos.2 (by linarith [θv_lt v])

lemma geo_le (v : VB s) (n : ℕ) : ∑ i ∈ Finset.range n, θv v ^ i ≤ Θv v := by
  have h1 := θv_lt v; have h0 := θv_pos v
  have := (summable_geometric_of_lt_one h0.le h1).sum_le_tsum (Finset.range n) fun i _ => by positivity
  rwa [tsum_geometric_of_lt_one h0.le h1] at this

/-- **推论 15.11 的显式形式。** -/
theorem Vq_exp (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (n ρ₀ : ℕ) (hout : ∀ k, 2 * (|z k| + (ρ₀ + n * Dw s mw : ℕ) + 1) ≤ s.ρ₀) :
    Vq v b W z ρ₀ ≤ θv v ^ n * (Z0 b W * Fr W ∅ 0) + (θv v ^ n * Cr v + 2 * ∑ i ∈ Finset.range n, θv v ^ i * nJ s (ρ₀ + (i + 1) * Dw s mw) + Θv v * Dt s) * Z0 b W +
      (∑ i ∈ Finset.range n, θv v ^ i * Bt v b z (ρ₀ + (i + 1) * Dw s mw)) * Z0 b W + Θv v * (Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0)) +
      2 * v.A₀ * c4 s * Θv v * TA b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + n * Dw s mw) := by
  have h1 := iter hW hle S M n ρ₀ hout
  have h2 := Vq_crude (b := b) hW hle S hout
  have hθ := θv_pos v
  have hZ := (Z0_pos b hW).le
  have hδ : 0 ≤ Fr W ∅ 0 - Fr (v.W0 b) ∅ 0 := sub_nonneg.2 (Fr_anti hW (v.W0_wt b) hle _ _)
  have hw : 0 ≤ mw * (s.L : ℝ) ^ (s.J + 1) := by have := pwp s; positivity
  have hA := A0_nonneg v; have hc4 := c4_nonneg (s := s)
  have hT : 0 ≤ TA b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + n * Dw s mw) := Finset.sum_nonneg fun c _ => integral_nonneg fun σ => f4t_nonneg hw _ _
  have hg := geo_le v n
  have h3 : ∀ i ∈ Finset.range n, θv v ^ i * Rr v b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + (i + 1) * Dw s mw) ≤
      2 * (θv v ^ i * nJ s (ρ₀ + (i + 1) * Dw s mw)) * Z0 b W + θv v ^ i * Bt v b z (ρ₀ + (i + 1) * Dw s mw) * Z0 b W + θv v ^ i * (Dt s * Z0 b W + Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) +
        2 * v.A₀ * c4 s * TA b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + n * Dw s mw)) := fun i hi => by
    have hin : ρ₀ + (i + 1) * Dw s mw ≤ ρ₀ + n * Dw s mw := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.mem_range.1 hi)) _
    have a1 := mul_le_mul_of_nonneg_left (Tt_TA (b := b) (z := z) (η := η) hW hw hin) (by positivity : 0 ≤ 2 * v.A₀ * c4 s)
    have a2 : Rr v b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + (i + 1) * Dw s mw) ≤ 2 * nJ s (ρ₀ + (i + 1) * Dw s mw) * Z0 b W + Bt v b z (ρ₀ + (i + 1) * Dw s mw) * Z0 b W +
        (Dt s * Z0 b W + Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) + 2 * v.A₀ * c4 s * TA b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + n * Dw s mw)) := by unfold Rr; linarith
    refine (mul_le_mul_of_nonneg_left a2 (pow_nonneg hθ.le i)).trans (le_of_eq (by ring))
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at h4
  have h5 := mul_le_mul_of_nonneg_right hg (by have := Dt_nonneg (s := s); positivity : 0 ≤ Dt s * Z0 b W + Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) + 2 * v.A₀ * c4 s * TA b W z (mw * (s.L : ℝ) ^ (s.J + 1)) η (ρ₀ + n * Dw s mw))
  have h6 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ.le n)
  refine h1.trans ((add_le_add h6 (h4.trans (add_le_add le_rfl h5))).trans (le_of_eq (by ring)))

end

end FC

end Flow

end ConformalPhi4
