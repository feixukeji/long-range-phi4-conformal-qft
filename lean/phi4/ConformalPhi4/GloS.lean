/-
尾部概率：把权在事件 `{T < O}` 之外乘以 `p`（`p` 为事件的概率），由二阶矩的界得到指数尾。
-/
import ConformalPhi4.GloR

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

variable {m : Md} (v : VB m.s)

/-- 只依赖第一分量的观测量。 -/
structure Ob (O : m.Om → ℝ) : Prop where
  meas : Measurable O
  nn : ∀ u, 0 ≤ O u
  fst : ∀ u u' : m.Om, (∀ c, (u.1 c).1 = (u'.1 c).1) → u.2 = u'.2 → O u = O u'

/-- 事件在临界测度下的概率。 -/
noncomputable def pA (A : Set m.Om) : ℝ := (∫⁻ u in A, m.WW₀ v u ∂m.P).toReal / ZZ (m.WW₀ v)

/-- `Z₀`。 -/
noncomputable abbrev Zc : ℝ := ZZ (m.WW₀ v)

lemma Zc_pos : 0 < Zc v := (m.WW₀_gw v).ZZ_pos
lemma Zc_le : Zc v ≤ 1 := (m.WW₀_gw v).ZZ_le

lemma intA_ne (A : Set m.Om) : ∫⁻ u in A, m.WW₀ v u ∂m.P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((setLIntegral_le_lintegral _ _).trans (m.WW₀_gw v).int_le)

lemma pA_eq (A : Set m.Om) : ∫⁻ u in A, m.WW₀ v u ∂m.P = ENNReal.ofReal (pA v A * Zc v) := by
  unfold pA; rw [div_mul_cancel₀ _ (Zc_pos v).ne', ENNReal.ofReal_toReal (intA_ne v A)]

lemma pA_nonneg (A : Set m.Om) : 0 ≤ pA v A := div_nonneg ENNReal.toReal_nonneg (Zc_pos v).le

lemma pA_mono {A B : Set m.Om} (h : A ⊆ B) : pA v A ≤ pA v B :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono (intA_ne v B) (lintegral_mono_set h)) (Zc_pos v).le

lemma pA_le (A : Set m.Om) : pA v A ≤ 1 := by
  rw [pA, div_le_one (Zc_pos v)]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (m.WW₀_gw v).int_le) (setLIntegral_le_lintegral _ _)

lemma pA_union {ι : Type*} (S : Finset ι) (A : ι → Set m.Om) : pA v (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, pA v (A i) := by
  have h : ENNReal.ofReal (pA v (⋃ i ∈ S, A i) * Zc v) ≤ ENNReal.ofReal ((∑ i ∈ S, pA v (A i)) * Zc v) := by
    rw [← pA_eq, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (pA_nonneg v _) (Zc_pos v).le]
    have h1 : (⋃ i ∈ S, A i) = ⋃ i : S, A i := by ext x; simp
    rw [h1]
    refine (lintegral_iUnion_le (μ := m.P) (fun i : S => A i) (m.WW₀ v)).trans ?_
    rw [tsum_fintype, Finset.sum_coe_sort S (fun i => ∫⁻ u in A i, m.WW₀ v u ∂m.P)]
    exact Finset.sum_le_sum fun i _ => le_of_eq (pA_eq v _)
  exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Finset.sum_nonneg fun i _ => pA_nonneg v _) (Zc_pos v).le)).1 h) (Zc_pos v)

/-- 倾斜的权。 -/
noncomputable def TW (O : m.Om → ℝ) (T p : ℝ) (u : m.Om) : ℝ≥0∞ := (if T < O u then 1 else ENNReal.ofReal p) * m.WW₀ v u

variable {v} {O : m.Om → ℝ} {T p : ℝ}

lemma TW_gw (hO : Ob O) (hp : 0 < p) (hp1 : p ≤ 1) : m.GW v (TW v O T p) where
  meas := (Measurable.ite (measurableSet_lt measurable_const hO.meas) measurable_const measurable_const).mul (m.WW₀_gw v).meas
  pos u := by
    unfold TW
    refine ENNReal.mul_pos ?_ ((m.WW₀_gw v).pos u).ne'
    split_ifs
    · exact one_ne_zero
    · exact (ENNReal.ofReal_pos.2 hp).ne'
  le u := by
    unfold TW
    refine mul_le_of_le_one_left' ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.ofReal_le_one.2 hp1
  fst u u' h1 h2 := by unfold TW; rw [hO.fst u u' h1 h2, (m.WW₀_gw v).fst u u' h1 h2]

/-- 倾斜的总质量。 -/
lemma TW_Z (hO : Ob O) (hp : pA v {u | T < O u} = p) (hp0 : 0 < p) : p * Zc v ≤ ZZ (TW v O T p) ∧ ZZ (TW v O T p) ≤ 2 * p * Zc v := by
  have hp1 : p ≤ 1 := hp ▸ pA_le v _
  have hZ := Zc_pos v
  have G := TW_gw (v := v) (T := T) hO hp0 hp1
  have hA : MeasurableSet {u | T < O u} := measurableSet_lt measurable_const hO.meas
  have e1 : ∫⁻ u, TW v O T p u ∂m.P = ENNReal.ofReal (p * Zc v) + ENNReal.ofReal p * ∫⁻ u in {u | T < O u}ᶜ, m.WW₀ v u ∂m.P := by
    rw [← lintegral_add_compl _ hA]
    congr 1
    · rw [← hp, ← pA_eq]
      refine setLIntegral_congr_fun hA fun u hu => ?_
      have : T < O u := hu
      simp only [TW, if_pos this, one_mul]
    · rw [← lintegral_const_mul _ (m.WW₀_gw v).meas]
      refine setLIntegral_congr_fun hA.compl fun u hu => ?_
      have : ¬ T < O u := hu
      simp only [TW, if_neg this]
  rw [G.ZZ_eq] at e1
  constructor
  · refine (ENNReal.ofReal_le_ofReal_iff G.ZZ_pos.le).1 ?_
    rw [e1]; exact le_self_add
  · refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [e1, show 2 * p * Zc v = p * Zc v + p * Zc v by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add le_rfl ?_
    rw [ENNReal.ofReal_mul hp0.le]
    refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (le_of_eq (m.WW₀_gw v).ZZ_eq)) _

/-- 二阶矩的下界。 -/
lemma TW_sq (hO : Ob O) (hp : pA v {u | T < O u} = p) (hT : 0 ≤ T) : ENNReal.ofReal (T ^ 2 * (p * Zc v)) ≤ ∫⁻ u, ENNReal.ofReal (O u ^ 2) * TW v O T p u ∂m.P := by
  have hA : MeasurableSet {u | T < O u} := measurableSet_lt measurable_const hO.meas
  refine le_trans ?_ (setLIntegral_le_lintegral {u | T < O u} _)
  rw [ENNReal.ofReal_mul (sq_nonneg T), ← hp, ← pA_eq, ← lintegral_const_mul _ (m.WW₀_gw v).meas]
  refine setLIntegral_mono' hA fun u hu => ?_
  have h1 : T < O u := hu
  simp only [TW, if_pos h1, one_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hT h1.le 2)) _

lemma TW_δ (hO : Ob O) (hp : pA v {u | T < O u} = p) (hp0 : 0 < p) : δδ v (TW v O T p) ≤ Real.log (1 / p) := by
  have hZ := Zc_pos v
  have G := TW_gw (v := v) (T := T) hO hp0 (hp ▸ pA_le v _)
  have h1 := (TW_Z hO hp hp0).1
  unfold δδ
  refine Real.log_le_log (div_pos hZ G.ZZ_pos) ?_
  rw [div_le_div_iff₀ G.ZZ_pos hp0]; linarith

/-- **指数尾。** -/
theorem tail (hO : Ob O) {C B Λ : ℝ} (hC : 0 < C) (hT : 0 ≤ T) (hB : 4 * C * B ≤ T ^ 2)
    (h : ∀ 𝒲, m.GW v 𝒲 → δδ v 𝒲 ≤ Λ → ∫⁻ u, ENNReal.ofReal (O u ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (C * (B + δδ v 𝒲 ^ 2) * ZZ 𝒲)) :
    pA v {u | T < O u} ≤ max (Real.exp (-Λ)) (Real.exp (-(T / (2 * √C)))) := by
  set p := pA v {u | T < O u} with hp
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hp0 : 0 < p := (Real.exp_pos _).trans h1
  have hp1 : p ≤ 1 := pA_le v _
  have hZ := Zc_pos v
  have G := TW_gw (v := v) (T := T) hO hp0 hp1
  have hl : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
  have h3 : Real.log (1 / p) < Λ := by have := (Real.lt_log_iff_exp_lt hp0).2 h1; rw [hl]; linarith
  have h4 : Real.log (1 / p) < T / (2 * √C) := by have := (Real.lt_log_iff_exp_lt hp0).2 h2; rw [hl]; linarith
  have h5 := TW_δ (v := v) hO hp.symm hp0
  have h6 := (TW_sq (v := v) hO hp.symm hT).trans (h _ G (h5.trans h3.le))
  obtain ⟨z1, z2⟩ := TW_Z (v := v) hO hp.symm hp0
  have hδ := G.δ_nonneg
  set δ := δδ v (TW v O T p)
  set Z := ZZ (TW v O T p)
  have hZ' : 0 < Z := G.ZZ_pos
  have h7 : δ < T / (2 * √C) := h5.trans_lt h4
  have hsC : 0 < √C := Real.sqrt_pos.2 hC
  have hTp : 0 < T := by
    by_contra h0
    have : T = 0 := le_antisymm (not_lt.1 h0) hT
    rw [this, zero_div] at h7; linarith
  have h8 : δ ^ 2 < T ^ 2 / (4 * C) := by
    have := pow_lt_pow_left₀ h7 hδ two_ne_zero
    rwa [div_pow, mul_pow, Real.sq_sqrt hC.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have h9 : C * (B + δ ^ 2) < T ^ 2 / 2 := by
    have a1 : C * δ ^ 2 < T ^ 2 / 4 := by
      calc C * δ ^ 2 < C * (T ^ 2 / (4 * C)) := mul_lt_mul_of_pos_left h8 hC
        _ = _ := by field_simp
    linarith
  have h10 : T ^ 2 * (p * Zc v) ≤ C * (B + δ ^ 2) * Z := by
    by_contra h11
    rw [not_le] at h11
    have h12 : 0 < T ^ 2 * (p * Zc v) := by positivity
    exact absurd h6 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff h12).2 h11))
  have h11 : C * (B + δ ^ 2) * Z < T ^ 2 / 2 * Z := mul_lt_mul_of_pos_right h9 hZ'
  have h12 : T ^ 2 / 2 * Z ≤ T ^ 2 / 2 * (2 * p * Zc v) := mul_le_mul_of_nonneg_left z2 (by positivity)
  linarith

/-- 粗的 Gauss 尾。 -/
theorem tail_g (hO : Ob O) {C : ℝ} (hC : 0 < C) (hT : 0 ≤ T) (h : ∀ 𝒲, m.GW v 𝒲 → ∫⁻ u, ENNReal.ofReal (O u ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (C * Real.log (2 / ZZ 𝒲) * ZZ 𝒲)) :
    pA v {u | T < O u} ≤ 2 / Zc v * Real.exp (-(T ^ 2 / (2 * C))) := by
  set p := pA v {u | T < O u} with hp
  have hZ := Zc_pos v
  rcases (pA_nonneg v {u | T < O u}).eq_or_lt with h0 | hp0
  · rw [hp, ← h0]; positivity
  rw [← hp] at hp0
  have hp1 : p ≤ 1 := pA_le v _
  have G := TW_gw (v := v) (T := T) hO hp0 hp1
  have h6 := (TW_sq (v := v) hO hp.symm hT).trans (h _ G)
  obtain ⟨z1, z2⟩ := TW_Z (v := v) hO hp.symm hp0
  set Z := ZZ (TW v O T p)
  have hZ' : 0 < Z := G.ZZ_pos
  have hl : 0 ≤ Real.log (2 / Z) := Real.log_nonneg (by rw [le_div_iff₀ hZ']; linarith [G.ZZ_le])
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  have h7 : Real.log (2 / Z) ≤ Real.log (2 / (p * Zc v)) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by positivity) z1)
  have h8 : T ^ 2 * (p * Zc v) ≤ 2 * C * Real.log (2 / (p * Zc v)) * (p * Zc v) := by
    calc _ ≤ C * Real.log (2 / Z) * Z := h6
      _ ≤ C * Real.log (2 / (p * Zc v)) * (2 * p * Zc v) := mul_le_mul (mul_le_mul_of_nonneg_left h7 hC.le) z2 hZ'.le (mul_nonneg hC.le (hl.trans h7))
      _ = _ := by ring
  have h9 := le_of_mul_le_mul_right h8 (by positivity)
  have h10 : T ^ 2 / (2 * C) ≤ Real.log (2 / (p * Zc v)) := by rw [div_le_iff₀ (by positivity)]; linarith
  have h11 := (Real.le_log_iff_exp_le (by positivity)).1 h10
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc p * Real.exp (T ^ 2 / (2 * C)) ≤ p * (2 / (p * Zc v)) := mul_le_mul_of_nonneg_left h11 hp0.le
    _ = _ := by field_simp

end

end Md

end FC

end Flow

end ConformalPhi4
