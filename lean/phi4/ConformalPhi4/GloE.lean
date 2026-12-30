/-
`V` 的期望的界，与近处的二阶矩（整个模型）。
-/
import ConformalPhi4.GloD

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma li5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f1 f2 f3 f4 : Ω → ℝ≥0∞} (f5 : Ω → ℝ≥0∞) (m1 : Measurable f1) (m2 : Measurable f2) (m3 : Measurable f3) (m4 : Measurable f4) :
    ∫⁻ u, (f1 u + f2 u + f3 u + f4 u + f5 u) ∂P = ∫⁻ u, f1 u ∂P + ∫⁻ u, f2 u ∂P + ∫⁻ u, f3 u ∂P + ∫⁻ u, f4 u ∂P + ∫⁻ u, f5 u ∂P := by
  have h12 : Measurable fun u => f1 u + f2 u := m1.add m2
  have h123 : Measurable fun u => f1 u + f2 u + f3 u := h12.add m3
  have h : Measurable fun u => f1 u + f2 u + f3 u + f4 u := h123.add m4
  rw [lintegral_add_left h, lintegral_add_left h123, lintegral_add_left h12, lintegral_add_left m1]

open Classical in
section

namespace Md

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r : ℤ} {S S₄ T₄ : ℝ}

include G in
/-- **`V` 的期望。** -/
theorem int_RV (H : m.Hy J Ds 𝒲 (ww m J mw) η r S S₄ T₄) (hJ : J ≤ m.s.J) (hρ : 0 ≤ m.s.ρ₀) (n : ℕ) {z : Pos} (hz : ∀ k, |z k| + (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw : ℕ) ≤ r) :
    ∫⁻ u, RV v J Ds 𝒲 η mw n z u ∂m.P ≤ ENNReal.ofReal (VBd v J Ds 𝒲 mw S S₄ T₄ n * ZZ 𝒲) := by
  have hw : 0 ≤ ww m J mw := by have := m.s.L0; unfold ww; positivity
  have hZm := G.zu_meas (J := J) (Ds := Ds)
  have hF : Measurable fun u => Fr (Wu J Ds 𝒲 u) ∅ 0 := by simp only [Fr0]; exact hZm.log.neg
  have hF0 : Measurable fun u => Fr ((v.low J Ds).W0 (m.bJ J u)) ∅ 0 := by
    simp only [← zu0_eq (v := v) (Ds := Ds) hJ, Fr0]; exact ((m.WW₀_gw v).zu_meas (J := J) (Ds := Ds)).log.neg
  have hB : ∀ ρ, Measurable fun b => ENNReal.ofReal (Bt (v.low J Ds) b z ρ) := fun ρ =>
    (((Finset.measurable_sum _ fun P _ => (bn_meas _ _ _ _).pow_const 2).const_mul _).add ((Finset.measurable_sum _ fun P _ => ((bn_meas _ _ _ _).pow_const 4).const_mul _).const_mul _)).ennreal_ofReal
  have hZ0 := G.ZZ_pos
  have hθ := (θv_pos (v.low J Ds)).le
  have p1 := Cr_nonneg (v.low J Ds) (show 0 ≤ (m.lo J Ds).ρ₀ from hρ)
  have p2 := (Θv_pos (v.low J Ds)).le
  have p3 := Dt_nonneg (s := m.lo J Ds)
  have pA := A0_nonneg v; have pc := c4_nonneg (s := m.lo J Ds)
  have p6 : 0 ≤ 2 * v.A₀ * c4 (m.lo J Ds) * Θv (v.low J Ds) := by positivity
  have p7 : ∀ ρ, 0 ≤ nJ (m.lo J Ds) ρ := fun ρ => nJ_nonneg ρ
  have pcg := cg_nonneg (0 : Sm) (K0 (m.lo J Ds)); have hL := m.s.L0
  have hS := H.S0; have hS4 := H.S40; have hT4 := H.T40; have hδ := G.δ_nonneg
  have hlog : 0 ≤ Real.log (1 / ZZ 𝒲) := Real.log_nonneg ((one_le_div hZ0).2 G.ZZ_le)
  set N := ∑ i ∈ Finset.range n, θv (v.low J Ds) ^ i * nJ (m.lo J Ds) (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hθ _) (p7 _)
  have hN1 : N ≤ Nθ (v.low J Ds) mw := nJ_sum (v.low J Ds) mw n
  set a1 := (cg 0 (K0 (m.lo J Ds)) + 5 * 247 ^ 3 * (m.s.L : ℝ) ^ 3) * S + 2 * v.A₀ * c4 (m.lo J Ds) * S₄ with ha1
  have ha0 : 0 ≤ a1 := by positivity
  -- 各项
  have t1 := G.int_F (J := J) (Ds := Ds) hJ
  have t2 := G.int_z (J := J) (Ds := Ds) hJ
  have t3 : ∀ i ∈ Finset.range n, ∫⁻ u, ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw)) * ENNReal.ofReal (zu J Ds 𝒲 u) ∂m.P ≤ ENNReal.ofReal (a1 * nJ (m.lo J Ds) (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw) * ZZ 𝒲) := fun i hi => by
    refine le_trans (le_of_eq (G.int_b (Ds := Ds) hJ (hB _))) (H.int_Bt (v := v) G fun k => le_trans (add_le_add le_rfl ?_) (hz k))
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.mem_range.1 hi)) _
  have t4 := G.int_δ (J := J) (Ds := Ds) hJ
  have t5 := (H.int_TA G hJ hw hz).2
  have m1 : Measurable fun u => ENNReal.ofReal (θv (v.low J Ds) ^ n) * ENNReal.ofReal (zu J Ds 𝒲 u * Fr (Wu J Ds 𝒲 u) ∅ 0) := (hZm.mul hF).ennreal_ofReal.const_mul _
  have m2 : ∀ c : ℝ, Measurable fun u => ENNReal.ofReal c * ENNReal.ofReal (zu J Ds 𝒲 u) := fun c => hZm.ennreal_ofReal.const_mul _
  have m3 : ∀ i, Measurable fun u => ENNReal.ofReal (θv (v.low J Ds) ^ i) * (ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw)) * ENNReal.ofReal (zu J Ds 𝒲 u)) := fun i =>
    (((hB _).comp (m.bJ_meas J)).mul hZm.ennreal_ofReal).const_mul _
  have m4 : Measurable fun u => ENNReal.ofReal (Θv (v.low J Ds)) * ENNReal.ofReal (zu J Ds 𝒲 u * (Fr (Wu J Ds 𝒲 u) ∅ 0 - Fr ((v.low J Ds).W0 (m.bJ J u)) ∅ 0)) := (hZm.mul (hF.sub hF0)).ennreal_ofReal.const_mul _
  unfold RV
  rw [li5 _ m1 (m2 _) (Finset.measurable_sum _ fun i _ => m3 i) m4, lintegral_finsetSum _ fun i _ => m3 i]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [t2]
  have s1 := mul_le_mul_right t1 (ENNReal.ofReal (θv (v.low J Ds) ^ n))
  have s4 := mul_le_mul_right t4 (ENNReal.ofReal (Θv (v.low J Ds)))
  have s5 := mul_le_mul_right t5 (ENNReal.ofReal (2 * v.A₀ * c4 (m.lo J Ds) * Θv (v.low J Ds)))
  have s3 : ∑ i ∈ Finset.range n, ENNReal.ofReal (θv (v.low J Ds) ^ i) * ∫⁻ u, ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw)) * ENNReal.ofReal (zu J Ds 𝒲 u) ∂m.P ≤ ENNReal.ofReal (N * a1 * ZZ 𝒲) := by
    refine (Finset.sum_le_sum fun i hi => mul_le_mul_right (t3 i hi) _).trans (le_of_eq ?_)
    rw [hN, Finset.sum_mul, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => by have := p7 (r1 (m.lo J Ds) + (i + 1) * Dw (m.lo J Ds) mw); positivity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hθ _)]; congr 1; ring
  refine (add_le_add (add_le_add (add_le_add (add_le_add s1 le_rfl) s3) s4) s5).trans ?_
  have hZδ : 0 ≤ ZZ 𝒲 * Real.log (ZZ (m.WW₀ v) / ZZ 𝒲) := mul_nonneg hZ0.le hδ
  have q4 : 0 ≤ Θv (v.low J Ds) * (ZZ 𝒲 * Real.log (ZZ (m.WW₀ v) / ZZ 𝒲)) := mul_nonneg p2 hZδ
  have q1 : 0 ≤ θv (v.low J Ds) ^ n * (ZZ 𝒲 * Real.log (1 / ZZ 𝒲)) := by positivity
  have q2 : 0 ≤ (θv (v.low J Ds) ^ n * Cr (v.low J Ds) + 2 * N + Θv (v.low J Ds) * Dt (m.lo J Ds)) * ZZ 𝒲 := by positivity
  have q3 : 0 ≤ N * a1 * ZZ 𝒲 := by positivity
  have q5 : 0 ≤ 2 * v.A₀ * c4 (m.lo J Ds) * Θv (v.low J Ds) * (T₄ * ZZ 𝒲) := by positivity
  rw [← ENNReal.ofReal_mul (pow_nonneg hθ _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul p6, ← ENNReal.ofReal_add q1 q2,
    ← ENNReal.ofReal_add (add_nonneg q1 q2) q3, ← ENNReal.ofReal_add (add_nonneg (add_nonneg q1 q2) q3) q4, ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg q1 q2) q3) q4) q5]
  refine ENNReal.ofReal_le_ofReal ?_
  have hδe : Real.log (ZZ (m.WW₀ v) / ZZ 𝒲) = δδ v 𝒲 := rfl
  rw [hδe]
  set Z := ZZ 𝒲; set δ := δδ v 𝒲; set Θ := Θv (v.low J Ds); set Dv := Dt (m.lo J Ds); set Nt := Nθ (v.low J Ds) mw; set C1 := cg 0 (K0 (m.lo J Ds)) + 5 * 247 ^ 3 * (m.s.L : ℝ) ^ 3
  set C2 := 2 * v.A₀ * c4 (m.lo J Ds); set l := Real.log (1 / Z); set θn := θv (v.low J Ds) ^ n; set cr := Cr (v.low J Ds)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hKv : Kv (v.low J Ds) mw = 2 * Nt + Θ + Nt * (C1 + C2) + C2 * Θ := rfl
  have hNt : 0 ≤ Nt := hN0.trans hN1
  unfold VBd
  rw [hKv]
  have key : θn * l + (θn * cr + 2 * N + Θ * Dv) + N * a1 + Θ * δ + C2 * Θ * T₄ ≤ (2 * Nt + Θ + Nt * (C1 + C2) + C2 * Θ) * (1 + S + S₄ + T₄ + Dv + δ) + θn * (l + cr) := by
    have k1 : N * a1 ≤ Nt * a1 := mul_le_mul_of_nonneg_right hN1 ha0
    have k2 : a1 ≤ (C1 + C2) * (S + S₄) := by rw [ha1]; nlinarith [mul_nonneg hC1 hS4, mul_nonneg hC2 hS]
    have k3 : Nt * a1 ≤ Nt * (C1 + C2) * (S + S₄) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k2 hNt
    have k4 : 0 ≤ (2 * Nt) * (S + S₄ + T₄ + Dv + δ) := by positivity
    have k5 : 0 ≤ Θ * (1 + S + S₄ + T₄) := by positivity
    have k6 : 0 ≤ Nt * (C1 + C2) * (1 + T₄ + Dv + δ) := by positivity
    have k7 : 0 ≤ C2 * Θ * (1 + S + S₄ + Dv + δ) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right key hZ0.le
  linarith

end Md

end

end FC

end Flow

end ConformalPhi4
