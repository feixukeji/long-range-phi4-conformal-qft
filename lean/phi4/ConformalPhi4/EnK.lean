/-
命题 15.10：一步的递推 `(1 + Ca) V(ρ₀) ≤ (Ca + 1/4) V(ρ') + R(ρ')`。
-/
import ConformalPhi4.EnS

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
variable (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ)

lemma mass_ν : ∫ _σ, (1 : ℝ) ∂(νW b W) = Z0 b W := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Z0, Zm, Finset.compl_empty,
    lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : (s.alg b).C → Yc)]

lemma const_ν (c : ℝ) : ∫ _σ, c ∂(νW b W) = c * Z0 b W := by
  rw [← mass_ν, ← integral_const_mul]; simp

lemma sE_pmono {K : SD.Cut s} {p q : Blk → Prop} (h : ∀ Q, p Q → q Q) {f : (s.alg b).C → Yc → ℝ} (hf : ∀ c y, 0 ≤ f c y) (σ : (s.alg b).C → Yc) : sE b K p f σ ≤ sE b K q f σ :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hc => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, h _ (Finset.mem_filter.1 hc).2⟩) fun _ _ _ => hf _ _

lemma nn_pmono {K : SD.Cut s} {p q : Blk → Prop} (h : ∀ Q, p Q → q Q) (σ : (s.alg b).C → Yc) : nn b K p σ ≤ nn b K q σ := sE_pmono h (fun _ _ => zero_le_one) σ

lemma ee_pmono {K : SD.Cut s} {p q : Blk → Prop} (h : ∀ Q, p Q → q Q) (σ : (s.alg b).C → Yc) : ee b K p σ ≤ ee b K q σ :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hc => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, h _ (Finset.mem_filter.1 hc).2⟩) fun _ _ _ => en_nonneg _ _

variable (b W z) in
/-- `E x`。 -/
noncomputable def xE (ρ : ℕ) : ℝ := ∫ σ, (xR (St b (K0 s)) σ z ρ : ℝ) ∂(νW b W)

variable (b W z) in
/-- `E Σ h`。 -/
noncomputable def aE (ρ : ℕ) : ℝ := ∫ σ, hh b (K0 s) W (InR s.L z ρ) σ ∂(νW b W)

variable (b W z) in
/-- `E Σ en`。 -/
noncomputable def eE (ρ : ℕ) : ℝ := ∫ σ, ee b (K0 s) (InR s.L z ρ) σ ∂(νW b W)

include hW in
lemma xE_mono (h : ρ ≤ ρ') : xE b W z ρ ≤ xE b W z ρ' := integral_mono (xR_ν hW _ _) (xR_ν hW _ _) fun σ => Nat.cast_le.2 (xR_mono h)

include hW in
lemma aE_mono (h : ρ ≤ ρ') : aE b W z ρ ≤ aE b W z ρ' := integral_mono (hh_ν hW _) (hh_ν hW _) fun σ => hh_mono hW (fun _ hq => InR_mono h hq) σ

include hW hle in
lemma ee_i (S : SM v) (hout : ∀ k, 2 * (|z k| + ρ + 1) ≤ s.ρ₀) (K : SD.Cut s) : Integrable (ee b K (InR s.L z ρ)) (νW b W) := by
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
  have h := ee_ν (b := b) H R hW hle (InR s.L z ρ) fun _ hq => hq
  exact h.congr (ae_of_all _ fun σ => ee_K (K := K') (K' := K) _ σ)

include hW hle in
lemma eE_mono (S : SM v) (hout : ∀ k, 2 * (|z k| + ρ' + 1) ≤ s.ρ₀) (h : ρ ≤ ρ') : eE b W z ρ ≤ eE b W z ρ' := integral_mono (ee_i hW hle S (fun k => le_trans (by
    have : (ρ : ℤ) ≤ ρ' := by exact_mod_cast h
    linarith) (hout k)) _) (ee_i hW hle S hout _) fun σ => ee_pmono (fun _ hq => InR_mono h hq) σ

lemma xE_nonneg : 0 ≤ xE b W z ρ := integral_nonneg fun _ => Nat.cast_nonneg _
lemma aE_nonneg : 0 ≤ aE b W z ρ := integral_nonneg fun _ => hh_nonneg _ _ _ _
lemma eE_nonneg : 0 ≤ eE b W z ρ := integral_nonneg fun _ => ee_nonneg _ _ _ _

lemma nJ_mono (h : ρ ≤ ρ') : nJ s ρ ≤ nJ s ρ' := by
  have := s.L0
  have h2 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast h
  unfold nJ; gcongr

include hW in
lemma nn_E (hρ : ρ + s.L ^ (s.J + 1) ≤ ρ') : ∫ σ, nn b (K0 s) (InR s.L z ρ) σ ∂(νW b W) ≤ (s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W := by
  have := νW_fin b hW
  rw [xE, ← integral_const_mul, ← const_ν, ← integral_add ((xR_ν hW _ _).const_mul _) (integrable_const _)]
  refine integral_mono (nn_ν hW _) (((xR_ν hW _ _).const_mul _).add (integrable_const _)) fun σ => ?_
  have := nn_bd (b := b) (K := K0 s) (z := z) (σ := σ) hρ
  have h2 := nJ_mono (s := s) (show ρ ≤ ρ' by omega)
  show _ ≤ (s.L : ℝ) ^ 6 * _ + nJ s ρ'
  linarith

include hW in
lemma tt_E (hρ : ρ + s.L ^ (s.J + 1) ≤ ρ') : ∫ σ, tt b (K0 s) (InR s.L z ρ) σ ∂(νW b W) ≤ (s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W := by
  have := νW_fin b hW
  rw [xE, ← integral_const_mul, ← const_ν, ← integral_add ((xR_ν hW _ _).const_mul _) (integrable_const _)]
  refine integral_mono (tt_ν hW _) (((xR_ν hW _ _).const_mul _).add (integrable_const _)) fun σ => ?_
  have := tt_bd (b := b) (K := K0 s) (z := z) (σ := σ) hρ
  have h2 := nJ_mono (s := s) (show ρ ≤ ρ' by omega)
  show _ ≤ (s.L : ℝ) ^ 6 * _ + nJ s ρ'
  linarith

/-- 坏块数的期望。 -/
theorem x_E (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) (hout : ∀ k, 2 * (|z k| + ρ' + 1) ≤ s.ρ₀) (h1 : ρ₀ + 125 * s.L ^ (s.J + 1) ≤ ρ) (h2 : ρ + s.L ^ (s.J + 1) ≤ ρ') :
    xE b W z ρ₀ ≤ 5 * 247 ^ 3 * (18 * (s.L : ℝ) ^ 3 / (s.ϱ ^ 2 * lam s) * aE b W z ρ' + 9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2) * (2 * qϱ s / lam s + p2 s) * ((s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W) +
      16 * (s.L : ℝ) ^ 6 / s.Am ^ 4 * eE b W z ρ' + ((s.L : ℝ) ^ 3)⁻¹ * xE b W z ρ' + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ' * Z0 b W) + Dt s * Z0 b W := by
  have := νW_fin b hW
  have hL := s.L0
  have hϱ := s.ϱ1
  have hl := lam_pos (s := s)
  have hAm := S.Am0
  have hρ : ρ ≤ ρ' := by omega
  have hB : Bs (s := s) b z ρ ≤ Bs (s := s) b z ρ' := Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, InR_mono hρ (Finset.mem_filter.1 hQ).2⟩) fun _ _ _ => sq_nonneg _
  have i1 := sE_ν (b := b) (K := K0 s) hW (InR s.L z ρ) (m1f_int (b := b))
  have i2 := sE_ν (b := b) (K := K0 s) hW (InR s.L z ρ) (f2_int b)
  have hout1 : ∀ k, 2 * (|z k| + ρ + 1) ≤ (s.ρ₀ : ℤ) := fun k => le_trans (by
    have : (ρ : ℤ) ≤ ρ' := by exact_mod_cast hρ
    linarith) (hout k)
  have i3 : Integrable (ee b (K0 s) (InR s.L z ρ)) (νW b W) := ee_i hW hle S hout1 _
  have i4 := xR_ν (b := b) (z := z) hW (K0 s) ρ
  set c1 : ℝ := 9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2) with hc1
  have hc1' : 0 ≤ c1 := by positivity
  set c2 : ℝ := 16 * (s.L : ℝ) ^ 6 / s.Am ^ 4 with hc2
  have hc2' : 0 ≤ c2 := by positivity
  -- 逐点的界取期望
  have e1 : xE b W z ρ₀ ≤ 5 * 247 ^ 3 * (c1 * (∫ σ, sE b (K0 s) (InR s.L z ρ) (m1f b) σ ∂(νW b W) + ∫ σ, sE b (K0 s) (InR s.L z ρ) (f2 b) σ ∂(νW b W)) +
      c2 * eE b W z ρ + ((s.L : ℝ) ^ 3)⁻¹ * xE b W z ρ + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ * Z0 b W) + Dt s * Z0 b W := by
    have j1 : Integrable (fun σ => c1 * (sE b (K0 s) (InR s.L z ρ) (m1f b) σ + sE b (K0 s) (InR s.L z ρ) (f2 b) σ)) (νW b W) := (i1.add i2).const_mul _
    have j2 : Integrable (fun σ => c2 * ee b (K0 s) (InR s.L z ρ) σ) (νW b W) := i3.const_mul _
    have j3 : Integrable (fun σ => ((s.L : ℝ) ^ 3)⁻¹ * (xR (St b (K0 s)) σ z ρ : ℝ)) (νW b W) := i4.const_mul _
    have j4 : Integrable (fun _ : (s.alg b).C → Yc => (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ) (νW b W) := integrable_const _
    have j5 : Integrable (fun _ : (s.alg b).C → Yc => Dt s) (νW b W) := integrable_const _
    have j12 : Integrable (fun σ => c1 * (sE b (K0 s) (InR s.L z ρ) (m1f b) σ + sE b (K0 s) (InR s.L z ρ) (f2 b) σ) + c2 * ee b (K0 s) (InR s.L z ρ) σ) (νW b W) := j1.add j2
    have j123 : Integrable (fun σ => c1 * (sE b (K0 s) (InR s.L z ρ) (m1f b) σ + sE b (K0 s) (InR s.L z ρ) (f2 b) σ) + c2 * ee b (K0 s) (InR s.L z ρ) σ + ((s.L : ℝ) ^ 3)⁻¹ * (xR (St b (K0 s)) σ z ρ : ℝ)) (νW b W) := j12.add j3
    have j1234 : Integrable (fun σ => c1 * (sE b (K0 s) (InR s.L z ρ) (m1f b) σ + sE b (K0 s) (InR s.L z ρ) (f2 b) σ) + c2 * ee b (K0 s) (InR s.L z ρ) σ + ((s.L : ℝ) ^ 3)⁻¹ * (xR (St b (K0 s)) σ z ρ : ℝ) + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ) (νW b W) := j123.add j4
    have k := integral_mono (xR_ν (b := b) (z := z) (ρ := ρ₀) hW (K0 s)) ((j1234.const_mul (5 * 247 ^ 3)).add j5) fun σ => x_bd (b := b) (K := K0 s) (z := z) (σ := σ) S.N1 S.hAm S.hD (fun k => by have := hout1 k; linarith) h1
    have k2 : ∫ σ, (5 * 247 ^ 3 * (c1 * (sE b (K0 s) (InR s.L z ρ) (m1f b) σ + sE b (K0 s) (InR s.L z ρ) (f2 b) σ) + c2 * ee b (K0 s) (InR s.L z ρ) σ + ((s.L : ℝ) ^ 3)⁻¹ * (xR (St b (K0 s)) σ z ρ : ℝ) + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ) + Dt s) ∂(νW b W) =
        5 * 247 ^ 3 * (c1 * (∫ σ, sE b (K0 s) (InR s.L z ρ) (m1f b) σ ∂(νW b W) + ∫ σ, sE b (K0 s) (InR s.L z ρ) (f2 b) σ ∂(νW b W)) +
          c2 * eE b W z ρ + ((s.L : ℝ) ^ 3)⁻¹ * xE b W z ρ + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ * Z0 b W) + Dt s * Z0 b W := by
      rw [integral_add (j1234.const_mul _) j5, integral_const_mul, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_add i1 i2, integral_const_mul,
        integral_const_mul, const_ν, const_ν]
      rfl
    exact k.trans k2.le
  have m1 := m1_bd (b := b) (K := K0 s) (W := W) hW (InR s.L z ρ)
  have m2 := m2_bd (b := b) (K := K0 s) (W := W) hW (InR s.L z ρ)
  have n1 := nn_E (b := b) (z := z) hW h2
  have hq := qϱ_pos (s := s)
  have hp := p2_pos (s := s)
  set M1 := ∫ σ, sE b (K0 s) (InR s.L z ρ) (m1f b) σ ∂(νW b W)
  set M2 := ∫ σ, sE b (K0 s) (InR s.L z ρ) (f2 b) σ ∂(νW b W)
  set NN := ∫ σ, nn b (K0 s) (InR s.L z ρ) σ ∂(νW b W)
  set Y := (s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W
  have m1' : M1 ≤ 2 / lam s * aE b W z ρ' + 2 * qϱ s / lam s * Y := by
    have a1 : lam s / 2 * M1 ≤ aE b W z ρ' + qϱ s * Y := m1.trans (add_le_add (aE_mono hW hρ) (mul_le_mul_of_nonneg_left n1 hq.le))
    have : M1 = 2 / lam s * (lam s / 2 * M1) := by field_simp
    rw [this]
    calc _ ≤ 2 / lam s * (aE b W z ρ' + qϱ s * Y) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have m2' : M2 ≤ p2 s * Y := m2.trans (mul_le_mul_of_nonneg_left n1 hp.le)
  have t1 : c1 * (M1 + M2) ≤ 18 * (s.L : ℝ) ^ 3 / (s.ϱ ^ 2 * lam s) * aE b W z ρ' + c1 * (2 * qϱ s / lam s + p2 s) * Y := by
    calc _ ≤ c1 * ((2 / lam s * aE b W z ρ' + 2 * qϱ s / lam s * Y) + p2 s * Y) := mul_le_mul_of_nonneg_left (add_le_add m1' m2') hc1'
      _ = _ := by rw [hc1]; field_simp; ring
  have t2 : c2 * eE b W z ρ ≤ c2 * eE b W z ρ' := mul_le_mul_of_nonneg_left (eE_mono hW hle S hout hρ) hc2'
  have t3 : ((s.L : ℝ) ^ 3)⁻¹ * xE b W z ρ ≤ ((s.L : ℝ) ^ 3)⁻¹ * xE b W z ρ' := mul_le_mul_of_nonneg_left (xE_mono hW hρ) (by positivity)
  have hZ := (Z0_pos b hW).le
  have t4 : (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ * Z0 b W ≤ (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ' * Z0 b W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) hZ
  refine e1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  linarith

end

end FC

end Flow

end ConformalPhi4
