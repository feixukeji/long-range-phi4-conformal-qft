/-
推论 15.11 对外层噪声积分：`V` 的界，以最粗的场的二阶矩、四次的尾项与亏量表示。
-/
import ConformalPhi4.GloB

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

/-- `Σ θ^i (块数)`。 -/
noncomputable def Nθ {s : SD} (v : VB s) (mw : ℕ) : ℝ := ∑' i : ℕ, θv v ^ i * ((4 + 2 * (i + 1) * (140 + Cn s * mw)) * (s.L : ℝ) + 1) ^ 3

lemma Nθ_sm {s : SD} (v : VB s) (mw : ℕ) : Summable fun i : ℕ => θv v ^ i * ((4 + 2 * (i + 1) * (140 + Cn s * mw)) * (s.L : ℝ) + 1) ^ 3 := by
  have h0 := (θv_pos v).le; have h1 := θv_lt v
  have hs : ∀ k : ℕ, Summable fun i : ℕ => (i : ℝ) ^ k * θv v ^ i := fun k => summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  set a := 2 * (140 + (Cn s : ℝ) * mw) * s.L with ha
  set c := (4 + 2 * (140 + (Cn s : ℝ) * mw)) * s.L + 1 with hc
  have e : (fun i : ℕ => θv v ^ i * ((4 + 2 * (i + 1) * (140 + Cn s * mw)) * (s.L : ℝ) + 1) ^ 3) = fun i : ℕ => a ^ 3 * ((i : ℝ) ^ 3 * θv v ^ i) + 3 * a ^ 2 * c * ((i : ℝ) ^ 2 * θv v ^ i) + 3 * a * c ^ 2 * ((i : ℝ) ^ 1 * θv v ^ i) + c ^ 3 * ((i : ℝ) ^ 0 * θv v ^ i) := by
    funext i; rw [ha, hc]; ring
  rw [e]
  exact ((((hs 3).mul_left _).add ((hs 2).mul_left _)).add ((hs 1).mul_left _)).add ((hs 0).mul_left _)

lemma Nθ_nonneg {s : SD} (v : VB s) (mw : ℕ) : 0 ≤ Nθ v mw := tsum_nonneg fun i => by have := θv_pos v; have := s.L0; positivity

lemma nJ_step {s : SD} (mw i : ℕ) : nJ s (r1 s + (i + 1) * Dw s mw) = ((4 + 2 * (i + 1) * (140 + Cn s * mw)) * (s.L : ℝ) + 1) ^ 3 := by
  have hL := s.L0
  unfold nJ r1 Dw; push_cast
  congr 1
  rw [pow_succ]; field_simp; ring

lemma nJ_sum {s : SD} (v : VB s) (mw n : ℕ) : ∑ i ∈ Finset.range n, θv v ^ i * nJ s (r1 s + (i + 1) * Dw s mw) ≤ Nθ v mw := by
  simp only [nJ_step]
  exact (Nθ_sm v mw).sum_le_tsum _ fun i _ => by have := θv_pos v; have := s.L0; positivity

/-- 噪声的四次项的尾部，对任意的胞腔。 -/
noncomputable def F4 (s : SD) (w η : ℝ) (c : Blk) (y : Yc) : ℝ :=
  if η * w ^ 4 * (s.L : ℝ) ^ (3 * c.lev) < s.D.om s.L (s.N + 2) c y.1 ^ 2 then w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.lev))⁻¹ * s.D.om s.L (s.N + 2) c y.1 ^ 4 else 0

lemma F4_eq {s : SD} (b : Sm) (w η : ℝ) (c : (s.alg b).C) : f4t b w η c = F4 s w η c.1 := rfl

lemma F4_nonneg {s : SD} {w : ℝ} (_hw : 0 ≤ w) (η : ℝ) (c : Blk) (y : Yc) : 0 ≤ F4 s w η c y := by
  have := s.L0; unfold F4; split_ifs <;> positivity

lemma F4_meas {s : SD} (w η : ℝ) (c : Blk) : Measurable (F4 s w η c) := by
  have h := om_ms1 (s := s) c
  exact Measurable.ite (measurableSet_lt measurable_const (h.pow_const 2)) ((h.pow_const 4).const_mul _) measurable_const

namespace Md

variable (m : Md) (v : VB m.s) (J : ℕ) (Ds : Finset Pos)

/-- 归纳中的量：区域 `|x| ≤ r` 中最粗的场的二阶矩、四次的矩与噪声的尾项。 -/
structure Hy (𝒲 : m.Om → ℝ≥0∞) (w η : ℝ) (r : ℤ) (S S₄ T₄ : ℝ) : Prop where
  S0 : 0 ≤ S
  S40 : 0 ≤ S₄
  T40 : 0 ≤ T₄
  hS : ∀ P ∈ (m.lo J Ds).Cs, (∀ k, |ctr m.s.L P k| ≤ r) → ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (S * ZZ 𝒲)
  hS4 : ∀ P ∈ (m.lo J Ds).Cs, (∀ k, |ctr m.s.L P k| ≤ r) → ∫⁻ u, ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (S₄ * ZZ 𝒲)
  hT4 : ∑ c ∈ Finset.univ.filter (fun c : m.C => c.1.lev ≤ J ∧ ∀ k, |ctr m.s.L c.1 k| ≤ r), ∫⁻ u, ENNReal.ofReal (F4 m.s w η c.1 (u.1 c)) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (T₄ * ZZ 𝒲)

variable {m v J Ds} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {w η : ℝ} {r : ℤ} {S S₄ T₄ : ℝ}

lemma bQ_meas (P : Blk) : Measurable fun u => (m.lo J Ds).bQ (m.bJ J u) P := (bn_meas _ _ _ _).comp (m.bJ_meas J)

include G in
/-- 最粗的场的贡献的积分。 -/
lemma Hy.int_Bt (H : m.Hy J Ds 𝒲 w η r S S₄ T₄) {z : Pos} {ρ : ℕ} (hz : ∀ k, |z k| + ρ ≤ r) :
    ∫⁻ u, ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z ρ) * 𝒲 u ∂m.P ≤
      ENNReal.ofReal (((cg 0 (K0 (m.lo J Ds)) + 5 * 247 ^ 3 * (m.s.L : ℝ) ^ 3) * S + 2 * v.A₀ * c4 (m.lo J Ds) * S₄) * nJ (m.lo J Ds) ρ * ZZ 𝒲) := by
  set a1 := cg 0 (K0 (m.lo J Ds)) + 5 * 247 ^ 3 * (m.s.L : ℝ) ^ 3 with h1
  set a2 := 2 * v.A₀ * c4 (m.lo J Ds) with h2
  have p1 : 0 ≤ a1 := by have := cg_nonneg (0 : Sm) (K0 (m.lo J Ds)); have := m.s.L0; positivity
  have p2 : 0 ≤ a2 := by have := A0_nonneg v; have := c4_nonneg (s := m.lo J Ds); positivity
  set F := (m.lo J Ds).Cs.filter (InR m.s.L z ρ) with hF
  have hZ : 0 ≤ ZZ 𝒲 := ENNReal.toReal_nonneg
  have hin : ∀ P ∈ F, P ∈ (m.lo J Ds).Cs ∧ ∀ k, |ctr m.s.L P k| ≤ r := fun P hP => by
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hP
    refine ⟨b1, fun k => ?_⟩
    have := b2 k; have := hz k; have := abs_sub_abs_le_abs_sub (ctr m.s.L P k) (z k)
    linarith
  have hcard : (F.card : ℝ) ≤ nJ (m.lo J Ds) ρ := top_card (s := m.lo J Ds) (z := z) F (fun x hx => ((m.lo J Ds).mem_Cs.1 (Finset.mem_filter.1 hx).1).1) fun x hx => (Finset.mem_filter.1 hx).2
  have e : ∀ u, ENNReal.ofReal (Bt (v.low J Ds) (m.bJ J u) z ρ) * 𝒲 u ≤ ∑ P ∈ F, (ENNReal.ofReal a1 * (ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u) +
      ENNReal.ofReal a2 * (ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) * 𝒲 u)) := fun u => by
    have hL := m.s.L0
    have e1 : Bt (v.low J Ds) (m.bJ J u) z ρ = ∑ P ∈ F, (a1 * (m.lo J Ds).bQ (m.bJ J u) P ^ 2 + a2 * ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [e1, ENNReal.ofReal_sum_of_nonneg fun P _ => by positivity, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => le_of_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul p1, ENNReal.ofReal_mul p2]; ring
  refine (lintegral_mono e).trans ?_
  have m1 : ∀ P, Measurable fun u => ENNReal.ofReal a1 * (ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u) := fun P => (((bQ_meas P).pow_const 2).ennreal_ofReal.mul G.meas).const_mul _
  have m2 : ∀ P, Measurable fun u => ENNReal.ofReal a2 * (ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) * 𝒲 u) := fun P => ((((bQ_meas P).pow_const 4).const_mul _).ennreal_ofReal.mul G.meas).const_mul _
  refine le_trans (le_of_eq (lintegral_finsetSum F fun P _ => (m1 P).add (m2 P))) ?_
  have h3 : ∀ P ∈ F, ∫⁻ u, (ENNReal.ofReal a1 * (ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u) + ENNReal.ofReal a2 * (ENNReal.ofReal ((((m.s.L : ℝ) ^ J) ^ 7)⁻¹ * (m.lo J Ds).bQ (m.bJ J u) P ^ 4) * 𝒲 u)) ∂m.P ≤
      ENNReal.ofReal ((a1 * S + a2 * S₄) * ZZ 𝒲) := fun P hP => by
    obtain ⟨b1, b2⟩ := hin P hP
    rw [lintegral_add_left (m1 P), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right (H.hS P b1 b2) _) (mul_le_mul_right (H.hS4 P b1 b2) _)).trans (le_of_eq ?_)
    have := H.S0; have := H.S40
    rw [← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_const]
  have := H.S0; have := H.S40
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (F.card : ℝ) * ((a1 * S + a2 * S₄) * ZZ 𝒲) ≤ nJ (m.lo J Ds) ρ * ((a1 * S + a2 * S₄) * ZZ 𝒲) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- 一个低层胞腔看作整个模型的胞腔。 -/
def up1 (hJ : J ≤ m.s.J) (c : m.Cq J Ds) : m.C := ⟨c.1, m.lo_Cl hJ c.2⟩

lemma up1_inj (hJ : J ≤ m.s.J) : Function.Injective (up1 (Ds := Ds) hJ) := fun c c' h => Subtype.ext (by
  have h1 : (up1 hJ c).1 = (up1 hJ c').1 := by rw [h]
  exact h1)

lemma mrg_up (hJ : J ≤ m.s.J) (c : m.Cq J Ds) (σ : m.Cq J Ds → Yc) (u : m.Om) : (m.mrg J Ds σ u).1 (up1 hJ c) = σ c := dif_pos c.2

/-- 一个胞腔的尾项。 -/
noncomputable def F4u (𝒲 : m.Om → ℝ≥0∞) (w η : ℝ) (c : m.C) (u : m.Om) : ℝ≥0∞ := ENNReal.ofReal (F4 m.s w η c.1 (u.1 c)) * 𝒲 u

include G in
lemma F4u_meas (c : m.C) : Measurable (F4u 𝒲 w η c) := ((F4_meas w η c.1).comp ((measurable_pi_apply c).comp measurable_fst)).ennreal_ofReal.mul G.meas

include G in
lemma TA_one (hJ : J ≤ m.s.J) (hw : 0 ≤ w) (u : m.Om) (c : m.Cq J Ds) :
    ENNReal.ofReal (∫ σ, f4t (s := m.lo J Ds) (m.bJ J u) w η c (σ c) ∂(νW (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u))) =
      ∫⁻ σ, F4u 𝒲 w η (up1 hJ c) (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) := by
  have hW := G.wt (J := J) (Ds := Ds) u
  have hf := f4t_ν (s := m.lo J Ds) hW w η c
  refine (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun σ => f4t_nonneg hw _ _)).trans ?_
  have hm : Measurable fun σ : ((m.lo J Ds).alg (m.bJ J u)).C → Yc => ENNReal.ofReal (F4 (m.lo J Ds) w η c.1 (σ c)) := ((F4_meas (s := m.lo J Ds) w η c.1).comp (measurable_pi_apply c)).ennreal_ofReal
  refine (lint_ν _ hW hm).trans (lintegral_congr fun σ => ?_)
  exact congrArg (fun y : Yc => ENNReal.ofReal (F4 m.s w η c.1 y) * 𝒲 (m.mrg J Ds σ u)) (mrg_up hJ c σ u).symm

include G in
lemma TA_eq (hJ : J ≤ m.s.J) (hw : 0 ≤ w) (z : Pos) (ρ : ℕ) (u : m.Om) : ENNReal.ofReal (TA (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) z w η ρ) =
    ∑ c ∈ Finset.univ.filter (fun c : m.Cq J Ds => InR m.s.L z ρ c.1), ∫⁻ σ, F4u 𝒲 w η (up1 hJ c) (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) := by
  refine (ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun σ => f4t_nonneg hw _ _).trans ?_
  exact Finset.sum_congr rfl fun c _ => TA_one G hJ hw u c

variable (J Ds) in
/-- 固定外层噪声的一项。 -/
noncomputable def F4v (𝒲 : m.Om → ℝ≥0∞) (w η : ℝ) (c : m.C) (u : m.Om) : ℝ≥0∞ := ∫⁻ σ, F4u 𝒲 w η c (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u))

include G in
lemma F4v_meas (c : m.C) : Measurable (F4v J Ds 𝒲 w η c) := in_meas (F4u_meas G c)

include G in
lemma F4v_int (hJ : J ≤ m.s.J) (c : m.C) : ∫⁻ u, F4v J Ds 𝒲 w η c u ∂m.P = ∫⁻ u, F4u 𝒲 w η c u ∂m.P := (m.lint (Ds := Ds) hJ (F4u_meas G c)).symm

include G in
/-- 噪声的尾项的积分。 -/
lemma Hy.int_TA (H : m.Hy J Ds 𝒲 w η r S S₄ T₄) (hJ : J ≤ m.s.J) (hw : 0 ≤ w) {z : Pos} {ρ : ℕ} (hz : ∀ k, |z k| + ρ ≤ r) :
    (Measurable fun u => ENNReal.ofReal (TA (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) z w η ρ)) ∧
    ∫⁻ u, ENNReal.ofReal (TA (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) z w η ρ) ∂m.P ≤ ENNReal.ofReal (T₄ * ZZ 𝒲) := by
  set F := (Finset.univ.filter (fun c : m.Cq J Ds => InR m.s.L z ρ c.1)).image (up1 hJ) with hF
  have e : (fun u => ENNReal.ofReal (TA (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) z w η ρ)) = fun u => ∑ c ∈ F, F4v J Ds 𝒲 w η c u := by
    funext u
    rw [TA_eq G hJ hw z ρ u, hF]
    rw [Finset.sum_image fun c _ c' _ h => up1_inj hJ h]; rfl
  rw [e]
  refine ⟨Finset.measurable_sum _ fun c _ => F4v_meas G c, ?_⟩
  rw [lintegral_finsetSum _ fun c _ => F4v_meas G c]
  simp only [F4v_int G hJ]
  refine le_trans ?_ H.hT4
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  obtain ⟨c', h1, rfl⟩ := Finset.mem_image.1 hc
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ((m.lo J Ds).mem_Cl.1 c'.2).1, fun k => ?_⟩
  have := (Finset.mem_filter.1 h1).2 k; have := hz k; have := abs_sub_abs_le_abs_sub (ctr m.s.L c'.1 k) (z k)
  show |ctr m.s.L c'.1 k| ≤ r
  linarith

end Md

end

end FC

end Flow

end ConformalPhi4
