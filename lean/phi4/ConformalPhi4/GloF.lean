/-
近处的二阶矩（整个模型）：`E_Q[(∫ g φ)²] ≤ C_κ + κ C E_Q V + …`。
-/
import ConformalPhi4.GloE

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

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r : ℤ} {S S₄ T₄ : ℝ} {g : Sm} {x₀ : E3} {d Cg : ℝ}

lemma φg_meas (g : Sm) : Measurable fun u : m.Om => ∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x := by
  have h2 : Measurable fun q : m.Om × E3 => (g : E3 → ℝ) q.2 * (m.φ q.1 : E3 → ℝ) q.2 :=
    ((sm_m g).comp measurable_snd).mul (joint_meas.comp ((m.φ_meas.comp measurable_fst).prodMk measurable_snd))
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

variable (v J Ds) in
/-- 近处的常数。 -/
noncomputable def NBd (Cg κ K V : ℝ) : ℝ := Aκ (v.low J Ds) Cg κ K + κ * Bκ (v.low J Ds) Cg * (36 * I4 * (((m.s.L : ℝ) ^ 6 + 2 / v.g₀) * V + nJ (m.lo J Ds) (r1 (m.lo J Ds))))

include G in
/-- **近处的二阶矩。** -/
theorem near_glo (H : m.Hy J Ds 𝒲 (ww m J mw) η r S S₄ T₄) (hJ : J ≤ m.s.J) (Sm' : SM (v.low J Ds)) (M : SMw (v.low J Ds) η mw) (hr : 2 * (r + 1) ≤ m.s.ρ₀) (hρ : 0 ≤ m.s.ρ₀) (n : ℕ)
    (T : TF (m.lo J Ds) g x₀ d Cg) (hreg : ∀ y : E3, ‖y - x₀‖ ≤ d → ∀ k, |y k| ≤ m.s.M) (hΔ : 4 * m.s.D.Δ ≤ 3) (hC : 40 * cSm (m.lo J Ds) * Cg ≤ 1) (hN : 2 ≤ m.s.N)
    (hz : ∀ a ∈ An (m.lo J Ds) x₀ d, ∀ k, |zJ (m.lo J Ds) a k| + (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw : ℕ) ≤ r) {κ : ℝ} (hκ : 0 < κ) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ u, ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u ∂m.P ≤
      ENNReal.ofReal (NBd v J Ds Cg κ K (VBd v J Ds 𝒲 mw S S₄ T₄ n) * ZZ 𝒲) + ENNReal.ofReal (64 * Real.exp (-K / 2) * Real.exp (‖m.s.D.Fs T.cs‖ ^ 2 / 2)) * ENNReal.ofReal (ZZ (m.WW₀ v)) := by
  have hI := I4_nonneg; have hL := m.s.L0; have hg0 := v.g0
  have hC0 := T.C0
  set A := Aκ (v.low J Ds) Cg κ K with hA
  set B := κ * Bκ (v.low J Ds) Cg with hB
  have hB0 : 0 ≤ B := by rw [hB]; unfold Bκ; positivity
  have hA0 : 0 ≤ A := by rw [hA]; unfold Aκ; positivity
  set c := 64 * Real.exp (-K / 2) * Real.exp (‖m.s.D.Fs T.cs‖ ^ 2 / 2) with hc
  set F := An (m.lo J Ds) x₀ d with hF
  set q : Pos → ℝ := fun a => 6 * vp (tJ (m.lo J Ds)) x₀ (ct m.s.L ⟨J, a⟩) with hq
  have hq0 : ∀ a, 0 ≤ q a := fun a => mul_nonneg (by norm_num) (vp_pos tJ_pos _ _).le
  have hqs : ∑ a ∈ F, q a ≤ 36 * I4 := by
    rw [hq, ← Finset.mul_sum]
    have := sum_An (s := m.lo J Ds) (x₀ := x₀) (d := d)
    calc _ ≤ 6 * (6 * I4) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  set lg := (m.s.L : ℝ) ^ 6 + 2 / v.g₀ with hlg
  have hlg0 : 0 ≤ lg := by positivity
  set nr := nJ (m.lo J Ds) (r1 (m.lo J Ds)) with hnr
  have hnr0 : 0 ≤ nr := nJ_nonneg _
  have hout : ∀ a ∈ F, ∀ k, 2 * (|zJ (m.lo J Ds) a k| + (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw : ℕ) + 1) ≤ m.s.ρ₀ := fun a ha k => by have := hz a ha k; linarith
  have ho : Hout (m.lo J Ds) x₀ d (r1 (m.lo J Ds)) := fun a ha k => by
    have h1 := hout a ha k
    have h2 : ((r1 (m.lo J Ds) : ℕ) : ℤ) ≤ (r1 (m.lo J Ds) + n * Dw (m.lo J Ds) mw : ℕ) := by exact_mod_cast Nat.le_add_right _ _
    show _ ≤ m.s.ρ₀
    linarith
  have hZm := G.zu_meas (J := J) (Ds := Ds)
  have G0 := m.WW₀_gw v
  -- 固定外层噪声
  have h1 : ∀ u, ∫⁻ σ, (fun u : m.Om => ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u) (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) ≤
      ENNReal.ofReal (A + B * (nr * (36 * I4))) * ENNReal.ofReal (zu J Ds 𝒲 u) + ∑ a ∈ F, ENNReal.ofReal (B * lg * q a) * RV v J Ds 𝒲 η mw n (zJ (m.lo J Ds) a) u + ENNReal.ofReal c * ENNReal.ofReal (zu J Ds (m.WW₀ v) u) := fun u => by
    have hW := G.wt (J := J) (Ds := Ds) u
    have h2 := near_sq (v := v.low J Ds) (b := m.bJ J u) T hreg hΔ hC hW (G.wle (Ds := Ds) hJ u) Sm' hN ho hκ hK
    have e1 : ∫⁻ σ, (fun u : m.Om => ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u) (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) =
        ∫⁻ σ, ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (Tot (s := m.lo J Ds) (m.bJ J u) σ : E3 → ℝ) x) ^ 2) * Wu J Ds 𝒲 u σ ∂(μC (s := m.lo J Ds) (m.bJ J u)) := lintegral_congr fun σ =>
      congrArg (fun f : Sm => ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (f : E3 → ℝ) x) ^ 2) * 𝒲 (m.mrg J Ds σ u)) (m.φ_mrg (Ds := Ds) hJ σ u)
    have e2 : ∫⁻ σ, (v.low J Ds).W0 (m.bJ J u) σ ∂(μC (s := m.lo J Ds) (m.bJ J u)) = ENNReal.ofReal (zu J Ds (m.WW₀ v) u) := by
      rw [G0.zu_eq u]; exact lintegral_congr fun σ => W0_eq (v := v) (Ds := Ds) hJ u σ
    rw [e1]
    refine h2.trans ?_
    rw [e2]
    refine add_le_add ?_ le_rfl
    have hz0 : 0 ≤ zu J Ds 𝒲 u := (G.zu_pos u).le
    have hVq : ∀ a, 0 ≤ Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (zJ (m.lo J Ds) a) (r1 (m.lo J Ds)) := fun a => Vq_nonneg
    have e3 : A * zu J Ds 𝒲 u + B * Vn (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) x₀ d ≤ (A + B * (nr * (36 * I4))) * zu J Ds 𝒲 u + ∑ a ∈ F, B * lg * q a * Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (zJ (m.lo J Ds) a) (r1 (m.lo J Ds)) := by
      have e4 : Vn (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) x₀ d = ∑ a ∈ F, (lg * q a * Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (zJ (m.lo J Ds) a) (r1 (m.lo J Ds)) + q a * (nr * zu J Ds 𝒲 u)) := by
        rw [Vn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        show 6 * (vp (tJ (m.lo J Ds)) x₀ (ct m.s.L ⟨J, a⟩) * (lg * _ + nr * zu J Ds 𝒲 u)) = _
        rw [hq]; ring
      rw [e4, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, Finset.mul_sum]
      have e5 : (∑ a ∈ F, q a) * (nr * zu J Ds 𝒲 u) ≤ 36 * I4 * (nr * zu J Ds 𝒲 u) := mul_le_mul_of_nonneg_right hqs (by positivity)
      have e6 := mul_le_mul_of_nonneg_left e5 hB0
      have e7 : ∑ a ∈ F, B * (lg * q a * Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (zJ (m.lo J Ds) a) (r1 (m.lo J Ds))) = ∑ a ∈ F, B * lg * q a * Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (zJ (m.lo J Ds) a) (r1 (m.lo J Ds)) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [e7]; linarith
    refine (ENNReal.ofReal_le_ofReal e3).trans (ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq (ENNReal.ofReal_mul (by positivity))) ?_))
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (mul_nonneg (mul_nonneg hB0 hlg0) (hq0 a)) (hVq a)]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hB0 hlg0) (hq0 a))]
    exact mul_le_mul_right (RV_ge G hJ Sm' M n (hout a ha) u) _
  -- 对外层噪声积分
  have hFm : Measurable fun u : m.Om => ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (m.φ u : E3 → ℝ) x) ^ 2) * 𝒲 u := ((φg_meas g).pow_const 2).ennreal_ofReal.mul G.meas
  rw [m.lint (Ds := Ds) hJ hFm]
  refine (lintegral_mono h1).trans ?_
  have m1 : Measurable fun u => ENNReal.ofReal (A + B * (nr * (36 * I4))) * ENNReal.ofReal (zu J Ds 𝒲 u) := hZm.ennreal_ofReal.const_mul _
  have m2 : ∀ a ∈ F, Measurable fun u => ENNReal.ofReal (B * lg * q a) * RV v J Ds 𝒲 η mw n (zJ (m.lo J Ds) a) u := fun a ha => (RV_meas G H hJ n (hz a ha)).const_mul _
  have m3 : Measurable fun u => ENNReal.ofReal (A + B * (nr * (36 * I4))) * ENNReal.ofReal (zu J Ds 𝒲 u) + ∑ a ∈ F, ENNReal.ofReal (B * lg * q a) * RV v J Ds 𝒲 η mw n (zJ (m.lo J Ds) a) u := m1.add (Finset.measurable_sum _ m2)
  rw [lintegral_add_left m3, lintegral_add_left m1, lintegral_finsetSum _ m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, G.int_z hJ, G0.int_z hJ]
  refine add_le_add ?_ le_rfl
  set Vb := VBd v J Ds 𝒲 mw S S₄ T₄ n with hVb
  have hZ0 := G.ZZ_pos
  have hVb0 : 0 ≤ Vb := by
    have h1 := H.S0; have h2 := H.S40; have h3 := H.T40; have h4 := G.δ_nonneg; have h5 := Dt_nonneg (s := m.lo J Ds); have h6 := Kv_nonneg (v.low J Ds) mw
    have h7 : 0 ≤ Real.log (1 / ZZ 𝒲) := Real.log_nonneg ((one_le_div hZ0).2 G.ZZ_le)
    have h8 := Cr_nonneg (v.low J Ds) (show 0 ≤ (m.lo J Ds).ρ₀ from hρ); have h9 := (θv_pos (v.low J Ds)).le
    rw [hVb]; unfold VBd; positivity
  have h3 : ∑ a ∈ F, ∫⁻ u, ENNReal.ofReal (B * lg * q a) * RV v J Ds 𝒲 η mw n (zJ (m.lo J Ds) a) u ∂m.P ≤ ∑ a ∈ F, ENNReal.ofReal (B * lg * q a * (Vb * ZZ 𝒲)) := Finset.sum_le_sum fun a ha => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hB0 hlg0) (hq0 a))]
    exact mul_le_mul_right (int_RV G H hJ hρ n (hz a ha)) _
  refine (add_le_add le_rfl h3).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (mul_nonneg (mul_nonneg hB0 hlg0) (hq0 a)) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg (mul_nonneg hB0 hlg0) (hq0 a)) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ∑ a ∈ F, B * lg * q a * (Vb * ZZ 𝒲) = (∑ a ∈ F, q a) * (B * lg * (Vb * ZZ 𝒲)) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4]
  have h5 : (∑ a ∈ F, q a) * (B * lg * (Vb * ZZ 𝒲)) ≤ 36 * I4 * (B * lg * (Vb * ZZ 𝒲)) := mul_le_mul_of_nonneg_right hqs (by positivity)
  refine (add_le_add le_rfl h5).trans (le_of_eq ?_)
  unfold NBd
  rw [← hA, ← hB]; ring

end Md

end

end FC

end Flow

end ConformalPhi4
