/-
命题 15.10 的迭代（推论 15.11）：四次的余项的拆分，截断函数的存在，几何级数的迭代。
-/
import ConformalPhi4.EnK2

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

variable (b) in
/-- 四次的项的尾部。 -/
noncomputable def f4t (w η : ℝ) (c : (s.alg b).C) (y : Yc) : ℝ :=
  if η * w ^ 4 * (s.L : ℝ) ^ (3 * c.1.lev) < s.D.om s.L (s.N + 2) c.1 y.1 ^ 2 then f4 b w c y else 0

lemma f4t_nonneg {w η : ℝ} (hw : 0 ≤ w) (c : (s.alg b).C) (y : Yc) : 0 ≤ f4t b w η c y := by
  unfold f4t; split_ifs
  · exact f4_nonneg hw _ _
  · exact le_rfl

lemma f4t_int (w η : ℝ) (c : (s.alg b).C) : Integrable (f4t b w η c) γY := by
  have hm : MeasurableSet {y : Yc | η * w ^ 4 * (s.L : ℝ) ^ (3 * c.1.lev) < s.D.om s.L (s.N + 2) c.1 y.1 ^ 2} := measurableSet_lt measurable_const ((om_ms1 c.1).pow_const 2)
  refine ((f4_int w c).indicator hm).congr (ae_of_all _ fun y => ?_)
  rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl

lemma f4_split {w η : ℝ} (hw : 0 < w) (hη : 0 ≤ η) (c : (s.alg b).C) (y : Yc) : f4 b w c y ≤ η * m1f b c y + w⁻¹ ^ 4 * s.ϱ ^ 4 + f4t b w η c y := by
  have hL := s.L1
  have hϱ := s.ϱ1
  have h0 := s.D.om_nonneg (L := s.L) (s.N + 2) c.1 y.1
  have hP : 1 ≤ (s.L : ℝ) ^ (3 * c.1.lev) := one_le_pow₀ hL.le
  have hPi : ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  have hm := m1f_nonneg c y
  have ht := f4t_nonneg (η := η) hw.le c y
  by_cases h1 : s.D.om s.L (s.N + 2) c.1 y.1 ≤ s.ϱ
  · have h2 : f4 b w c y ≤ w⁻¹ ^ 4 * s.ϱ ^ 4 := by
      unfold f4
      calc _ ≤ w⁻¹ ^ 4 * 1 * s.ϱ ^ 4 := by gcongr
        _ = _ := by ring
    have := mul_nonneg hη hm; linarith
  · push Not at h1
    have hpos : 0 ≤ w⁻¹ ^ 4 * s.ϱ ^ 4 := by positivity
    by_cases h2 : η * w ^ 4 * (s.L : ℝ) ^ (3 * c.1.lev) < s.D.om s.L (s.N + 2) c.1 y.1 ^ 2
    · have h3 : f4t b w η c y = f4 b w c y := if_pos h2
      have := mul_nonneg hη hm; linarith
    · push Not at h2
      have h3 : m1f b c y = s.D.om s.L (s.N + 2) c.1 y.1 ^ 2 := if_pos h1
      have h4 : f4 b w c y ≤ η * m1f b c y := by
        rw [h3, f4]
        set o := s.D.om s.L (s.N + 2) c.1 y.1
        calc w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * o ^ 4 = (w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * o ^ 2) * o ^ 2 := by ring
          _ ≤ (w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * o ^ 2) * (η * w ^ 4 * (s.L : ℝ) ^ (3 * c.1.lev)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = η * o ^ 2 := by field_simp
      linarith

variable (b W z) in
/-- 噪声的尾项。 -/
noncomputable def Tt (w η : ℝ) (ρ : ℕ) : ℝ := ∫ σ, sE b (K0 s) (InR s.L z ρ) (f4t b w η) σ ∂(νW b W)

lemma T4_eq (w : ℝ) : T4 (s := s) b W z w ρ = ∫ σ, sE b (K0 s) (InR s.L z ρ) (f4 b w) σ ∂(νW b W) := rfl

/-- 四次的余项的拆分。 -/
theorem T4_split (hW : Wt W) {w η : ℝ} (hw : 0 < w) (hη : 0 ≤ η) (hρ : ρ + s.L ^ (s.J + 1) ≤ ρ') :
    T4 (s := s) b W z w ρ ≤ 2 * η / lam s * aE b W z ρ' + (2 * η * qϱ s / lam s + w⁻¹ ^ 4 * s.ϱ ^ 4) * ((s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W) + Tt b W z w η ρ' := by
  have hl := lam_pos (s := s); have hq := qϱ_pos (s := s); have hϱ := s.ϱ1
  have h12 : ρ ≤ ρ' := by omega
  have i1 := sE_ν (b := b) (K := K0 s) hW (InR s.L z ρ) (m1f_int (b := b))
  have i2 := nn_ν (b := b) (K := K0 s) hW (InR s.L z ρ)
  have i3 := sE_ν (b := b) (K := K0 s) hW (InR s.L z ρ) (f4t_int w η)
  have a1 : T4 (s := s) b W z w ρ ≤ η * ∫ σ, sE b (K0 s) (InR s.L z ρ) (m1f b) σ ∂(νW b W) + w⁻¹ ^ 4 * s.ϱ ^ 4 * ∫ σ, nn b (K0 s) (InR s.L z ρ) σ ∂(νW b W) + ∫ σ, sE b (K0 s) (InR s.L z ρ) (f4t b w η) σ ∂(νW b W) := by
    have j1 : Integrable (fun σ => η * sE b (K0 s) (InR s.L z ρ) (m1f b) σ) (νW b W) := i1.const_mul _
    have j2 : Integrable (fun σ => w⁻¹ ^ 4 * s.ϱ ^ 4 * nn b (K0 s) (InR s.L z ρ) σ) (νW b W) := i2.const_mul _
    have j12 : Integrable (fun σ => η * sE b (K0 s) (InR s.L z ρ) (m1f b) σ + w⁻¹ ^ 4 * s.ϱ ^ 4 * nn b (K0 s) (InR s.L z ρ) σ) (νW b W) := j1.add j2
    rw [T4_eq, ← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2, ← integral_add j12 i3]
    refine integral_mono (sE_ν hW _ (f4_int w)) (j12.add i3) fun σ => ?_
    show sE b (K0 s) _ _ σ ≤ η * sE b (K0 s) _ _ σ + _ * sE b (K0 s) _ _ σ + sE b (K0 s) _ _ σ
    rw [sE, sE, sE, sE, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_one]; exact f4_split hw hη _ _
  have a2 := m1_bd (b := b) (K := K0 s) (W := W) hW (InR s.L z ρ)
  have a3 := nn_E (b := b) (z := z) hW hρ
  have a4 : ∫ σ, sE b (K0 s) (InR s.L z ρ) (f4t b w η) σ ∂(νW b W) ≤ Tt b W z w η ρ' :=
    integral_mono i3 (sE_ν hW _ (f4t_int w η)) fun σ => sE_pmono (fun _ h => InR_mono h12 h) (f4t_nonneg hw.le) σ
  set Y := (s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W
  set M1 := ∫ σ, sE b (K0 s) (InR s.L z ρ) (m1f b) σ ∂(νW b W)
  have a5 : M1 ≤ 2 / lam s * aE b W z ρ' + 2 * qϱ s / lam s * Y := by
    have b1 : lam s / 2 * M1 ≤ aE b W z ρ' + qϱ s * Y := a2.trans (add_le_add (aE_mono hW h12) (mul_le_mul_of_nonneg_left a3 hq.le))
    have : M1 = 2 / lam s * (lam s / 2 * M1) := by field_simp
    rw [this]
    calc _ ≤ 2 / lam s * (aE b W z ρ' + qϱ s * Y) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = _ := by ring
  have a6 := mul_le_mul_of_nonneg_left a5 hη
  have a7 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ w⁻¹ ^ 4 * s.ϱ ^ 4)
  calc _ ≤ _ := a1
    _ ≤ η * (2 / lam s * aE b W z ρ' + 2 * qϱ s / lam s * Y) + w⁻¹ ^ 4 * s.ϱ ^ 4 * Y + Tt b W z w η ρ' := add_le_add (add_le_add a6 a7) a4
    _ = _ := by ring

/-- 每一步的宽度（以 `L^{J+1}` 为单位）。 -/
noncomputable def Cn (s : SD) : ℕ := ⌈(ex_cut (s.N + 2)).choose⌉₊

lemma Cn_ge : (ex_cut (s.N + 2)).choose ≤ Cn s := Nat.le_ceil _

/-- **截断函数的存在。** -/
theorem ex_K (z : Pos) (ρ₀ mw : ℕ) (hmw : 1 ≤ mw) (hout : ∀ k, 2 * (|z k| + (ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1) : ℕ) + 1) ≤ s.ρ₀) :
    ∃ K : SD.Cut s, K.w = mw * (s.L : ℝ) ^ (s.J + 1) ∧ Rgn K z (ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1)) ∧ Inn K z ρ₀ (ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1)) := by
  obtain ⟨hC1, hC⟩ := (ex_cut (s.N + 2)).choose_spec
  set C := (ex_cut (s.N + 2)).choose with hCd
  have hCn : C ≤ Cn s := Cn_ge
  have hp := pwp s
  have hmw' : (1 : ℝ) ≤ mw := by exact_mod_cast hmw
  set P : ℝ := (s.L : ℝ) ^ (s.J + 1) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ s.L1.le
  have hw : 0 < (mw : ℝ) * P := by positivity
  have hCw : 0 < C * (mw * P) := by positivity
  set r : ℝ := ρ₀ + 3 * P with hr
  obtain ⟨a, b', h1, h2, h3, h4, h5, h6⟩ := hC (fun k => (z k : ℝ)) r (r + C * (mw * P)) (by positivity) (by linarith)
  have e1 : C / (r + C * (mw * P) - r) = ((mw : ℝ) * P)⁻¹ := by rw [add_sub_cancel_left]; field_simp
  rw [e1] at h5 h6
  have hcast : ((ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1) : ℕ) : ℝ) = ρ₀ + (13 + Cn s * mw) * P := by push_cast; rfl
  have hCm : C * (mw * P) ≤ Cn s * mw * P := by rw [← mul_assoc]; gcongr
  refine ⟨⟨a, b', fun k => (z k : ℝ), r + C * (mw * P), mw * P, h1, h2, h3, h5, h6, by nlinarith, ?_⟩, rfl, ⟨fun _ => rfl, ?_, hout⟩, ⟨Nat.le_add_right _ _, fun x hx => h4 x ?_⟩⟩
  · have hz : ‖(fun k => (z k : ℝ) : E3)‖ + (ρ₀ + (13 + Cn s * mw) * P) + 2 ≤ s.Mc := by
      have h7 : ‖(fun k => (z k : ℝ) : E3)‖ ≤ s.Mc - (ρ₀ + (13 + Cn s * mw) * P) - 2 := by
        have h8 : ∀ k, |(z k : ℝ)| ≤ s.Mc - (ρ₀ + (13 + Cn s * mw) * P) - 2 := fun k => by
          have h9 := hout k; have h10 := s.hM; have h11 := s.hMc
          have h12 := abs_nonneg (z k)
          have h13 : |z k| + ((ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1) : ℕ) : ℤ) + 2 ≤ s.Mc := by
            have : (0 : ℤ) ≤ ((ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
            omega
          have h14 : ((|z k| + ((ρ₀ + (13 + Cn s * mw) * s.L ^ (s.J + 1) : ℕ) : ℤ) + 2 : ℤ) : ℝ) ≤ s.Mc := by exact_mod_cast h13
          rw [Int.cast_add, Int.cast_add, Int.cast_abs, Int.cast_natCast, hcast] at h14
          push_cast at h14
          linarith
        exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h8 0))).2 fun k => by rw [Real.norm_eq_abs]; exact h8 k
      linarith
    linarith
  · refine le_trans ?_ hcast.ge
    show r + C * (mw * P) + 6 * P ≤ _
    rw [hr]; linarith
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k; rw [Real.norm_eq_abs]; exact hx k

end

end FC

end Flow

end ConformalPhi4
