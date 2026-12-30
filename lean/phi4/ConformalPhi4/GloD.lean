/-
`V` 的期望与近处的二阶矩，对整个模型。
-/
import ConformalPhi4.GloC

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

namespace Md

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r : ℤ} {S S₄ T₄ : ℝ}

/-- 亏量 `δ = ln(Z_{𝒲₀}/Z_𝒲)`。 -/
noncomputable def δδ (v : VB m.s) (𝒲 : m.Om → ℝ≥0∞) : ℝ := Real.log (ZZ (m.WW₀ v) / ZZ 𝒲)

include G in
lemma GW.ZZ_le0 : ZZ 𝒲 ≤ ZZ (m.WW₀ v) := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (m.WW₀_gw v).int_le) (lintegral_mono G.le)

include G in
lemma GW.δ_nonneg : 0 ≤ δδ v 𝒲 := Real.log_nonneg ((one_le_div G.ZZ_pos).2 G.ZZ_le0)

/-- 递推的宽度。 -/
noncomputable abbrev ww (m : Md) (J mw : ℕ) : ℝ := mw * (m.s.L : ℝ) ^ (J + 1)

/-- 常数。 -/
noncomputable def Kv {s : SD} (v : VB s) (mw : ℕ) : ℝ := 2 * Nθ v mw + Θv v + Nθ v mw * (cg 0 (K0 s) + 5 * 247 ^ 3 * (s.L : ℝ) ^ 3 + 2 * v.A₀ * c4 s) + 2 * v.A₀ * c4 s * Θv v

lemma Kv_nonneg {s : SD} (v : VB s) (mw : ℕ) : 0 ≤ Kv v mw := by
  have := Nθ_nonneg v mw; have := Θv_pos v; have := cg_nonneg (0 : Sm) (K0 s); have := s.L0; have := A0_nonneg v; have := c4_nonneg (s := s)
  unfold Kv; positivity

variable (v J Ds 𝒲 mw S S₄ T₄) in
/-- `V` 的界。 -/
noncomputable def VBd (n : ℕ) : ℝ := Kv (v.low J Ds) mw * (1 + S + S₄ + T₄ + Dt (m.lo J Ds) + δδ v 𝒲) + θv (v.low J Ds) ^ n * (Real.log (1 / ZZ 𝒲) + Cr (v.low J Ds))

variable (v J Ds 𝒲 η mw) in
/-- 固定外层噪声时 `V` 的显式上界。 -/
noncomputable def RV (n : ℕ) (z : Pos) (u : m.Om) : ℝ≥0∞ :=
  ENNReal.ofReal (θv (v.low J Ds) ^ n) * ENNReal.ofReal (zu J Ds 𝒲 u * Fr (Wu J Ds 𝒲 u) ∅ 0) +
  ENNReal.ofReal (θv (v.low J Ds) ^ n * Cr (v.low J Ds) + 2 * ∑ i ∈ Finset.range n, θv (v.low J Ds) ^ i * nJ (m.lo J Ds) (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw) + Θv (v.low J Ds) * Dt (m.lo J Ds)) * ENNReal.ofReal (zu J Ds 𝒲 u) +
  ∑ i ∈ Finset.range n, ENNReal.ofReal (θv (v.low J Ds) ^ i) * (ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw)) * ENNReal.ofReal (zu J Ds 𝒲 u)) +
  ENNReal.ofReal (Θv (v.low J Ds)) * ENNReal.ofReal (zu J Ds 𝒲 u * (Fr (Wu J Ds 𝒲 u) ∅ 0 - Fr ((v.low J Ds).W0 (m.bJ J u)) ∅ 0)) +
  ENNReal.ofReal (2 * v.A₀ * c4 (m.lo J Ds) * Θv (v.low J Ds)) * ENNReal.ofReal (TA (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) z (ww m J mw) η (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw))

lemma Cr_nonneg {s : SD} (v : VB s) (h : 0 ≤ s.ρ₀) : 0 ≤ Cr v := by
  have h1 := v.cV0; have h2 := A0_nonneg v; have h3 := v.g0; have h4 := v.se.β_nonneg
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have : (0 : ℝ) ≤ s.ρ₀ := by exact_mod_cast h
  unfold Cr Cb; positivity

include G in
lemma RV_ge (hJ : J ≤ m.s.J) (Sm : SM (v.low J Ds)) (M : SMw (v.low J Ds) η mw) (n : ℕ) {z : Pos} (hout : ∀ k, 2 * (|z k| + (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw : ℕ) + 1) ≤ m.s.ρ₀) (u : m.Om) :
    ENNReal.ofReal (Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) z (r1 (m.lo J Ds))) ≤ RV v J Ds 𝒲 η mw n z u := by
  have hW := G.wt (J := J) (Ds := Ds) u
  have hle := G.wle (Ds := Ds) hJ u
  have h := Vq_exp (v := v.low J Ds) (b := m.bJ J u) (z := z) hW hle Sm M n (r1 (m.lo J Ds)) hout
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  have hθ := (θv_pos (v.low J Ds)).le
  have hz : 0 ≤ zu J Ds 𝒲 u := (G.zu_pos u).le
  have hρ : 0 ≤ (m.lo J Ds).ρ₀ := by have h1 := hout 0; have := abs_nonneg (z 0); show 0 ≤ m.s.ρ₀; omega
  have p1 := Cr_nonneg (v.low J Ds) hρ
  have p2 := (Θv_pos (v.low J Ds)).le
  have p3 := Dt_nonneg (s := m.lo J Ds)
  have p4 : 0 ≤ Fr (Wu J Ds 𝒲 u) ∅ 0 - Fr ((v.low J Ds).W0 (m.bJ J u)) ∅ 0 := sub_nonneg.2 (Fr_anti hW ((v.low J Ds).W0_wt (m.bJ J u)) hle _ _)
  have p5 : 0 ≤ Fr (Wu J Ds 𝒲 u) ∅ 0 := Fr_nonneg hW _ _
  have p6 : 0 ≤ 2 * v.A₀ * c4 (m.lo J Ds) * Θv (v.low J Ds) := by have := A0_nonneg v; have := c4_nonneg (s := m.lo J Ds); positivity
  have p7 : ∀ ρ, 0 ≤ nJ (m.lo J Ds) ρ := fun ρ => nJ_nonneg ρ
  have p8 : ∀ ρ, 0 ≤ Bt (v.low J Ds) (m.bJ J u) z ρ := fun ρ => Bt_nonneg
  have p9 : 0 ≤ ∑ i ∈ Finset.range n, θv (v.low J Ds) ^ i * nJ (m.lo J Ds) (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw) := Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hθ _) (p7 _)
  have e1 : ENNReal.ofReal (∑ i ∈ Finset.range n, θv (v.low J Ds) ^ i * Bt (v.low J Ds) (m.bJ J u) z (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw)) * ENNReal.ofReal (zu J Ds 𝒲 u) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (θv (v.low J Ds) ^ i) * (ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw)) * ENNReal.ofReal (zu J Ds 𝒲 u)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (pow_nonneg hθ _) (p8 _), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (pow_nonneg hθ _), mul_assoc]
  unfold RV
  rw [← e1, ← ENNReal.ofReal_mul (pow_nonneg hθ _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hθ _) (p8 _)), ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul p6]
  refine (ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)) le_rfl)

include G in
lemma RV_meas (H : m.Hy J Ds 𝒲 (ww m J mw) η r S S₄ T₄) (hJ : J ≤ m.s.J) (n : ℕ) {z : Pos} (hz : ∀ k, |z k| + (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw : ℕ) ≤ r) : Measurable (RV v J Ds 𝒲 η mw n z) := by
  have hw : 0 ≤ ww m J mw := by have := m.s.L0; unfold ww; positivity
  have hZ := G.zu_meas (J := J) (Ds := Ds)
  have hF : Measurable fun u => Fr (Wu J Ds 𝒲 u) ∅ 0 := by simp only [Fr0]; exact hZ.log.neg
  have hF0 : Measurable fun u => Fr ((v.low J Ds).W0 (m.bJ J u)) ∅ 0 := by
    simp only [← zu0_eq (v := v) (Ds := Ds) hJ, Fr0]; exact ((m.WW₀_gw v).zu_meas (J := J) (Ds := Ds)).log.neg
  have hB : ∀ ρ, Measurable fun u => Bt (v.low J Ds) (m.bJ J u) z ρ := fun ρ =>
    ((Finset.measurable_sum _ fun P _ => (bQ_meas (m := m) (J := J) (Ds := Ds) P).pow_const 2).const_mul _).add ((Finset.measurable_sum _ fun P _ => ((bQ_meas (m := m) (J := J) (Ds := Ds) P).pow_const 4).const_mul _).const_mul _)
  unfold RV
  exact ((((hZ.mul hF).ennreal_ofReal.const_mul _).add (hZ.ennreal_ofReal.const_mul _)).add (Finset.measurable_sum _ fun i _ => ((hB _).ennreal_ofReal.mul hZ.ennreal_ofReal).const_mul _)).add ((hZ.mul (hF.sub hF0)).ennreal_ofReal.const_mul _) |>.add
    ((H.int_TA G hJ hw hz).1.const_mul _)

end Md

end

end FC

end Flow

end ConformalPhi4
