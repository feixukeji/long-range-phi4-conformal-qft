/-
命题 15.10：各个量只依赖揭示的次序，不依赖截断函数。大涨落的界。
-/
import ConformalPhi4.EnE1

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {C : Type*} [Fintype C] [DecidableEq C]

lemma finA_congr {S S' : Strat C} (h : S.nxt = S'.nxt) (σ : C → Yc) : ∀ (n : ℕ) (E : Finset C), S.finA σ n E = S'.finA σ n E
  | 0, _ => rfl
  | n + 1, E => by
    simp only [Strat.finA, h]
    split <;> [rfl; exact finA_congr h σ n _]

lemma preA_congr {S S' : Strat C} (h : S.nxt = S'.nxt) (σ : C → Yc) (c : C) : ∀ (n : ℕ) (E : Finset C), S.preA σ c n E = S'.preA σ c n E
  | 0, _ => rfl
  | n + 1, E => by
    simp only [Strat.preA, h]
    split
    · rfl
    · split <;> [rfl; exact preA_congr h σ c n _]

end Reveal

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {b : Sm} {K K' : SD.Cut s}

lemma Ef_K (σ : (s.alg b).C → Yc) : Ef (St b K) σ = Ef (St b K') σ := finA_congr (S := St b K) (S' := St b K') rfl σ _ _
lemma pre_K (σ : (s.alg b).C → Yc) (c : (s.alg b).C) : pre (St b K) σ c = pre (St b K') σ c := preA_congr (S := St b K) (S' := St b K') rfl σ c _ _
lemma Ph_K (σ : (s.alg b).C → Yc) : Ph b K σ = Ph b K' σ := by
  show b + ∑ c ∈ Ef (St b K) σ, s.D.Ic s.L c.1 (σ c).1 = b + ∑ c ∈ Ef (St b K') σ, s.D.Ic s.L c.1 (σ c).1
  rw [Ef_K (K' := K')]
lemma Om_K (σ : (s.alg b).C → Yc) : Ωf (St b K) σ = Ωf (St b K') σ := by unfold Ωf; rw [Ef_K (K' := K')]
lemma fin_K (σ : (s.alg b).C → Yc) : fin' (St b K) σ = fin' (St b K') σ := by unfold fin'; rw [Om_K (K' := K')]

lemma sE_K (p : Blk → Prop) (f : (s.alg b).C → Yc → ℝ) (σ : (s.alg b).C → Yc) : sE b K p f σ = sE b K' p f σ := by unfold sE; rw [Ef_K (K' := K')]
lemma ee_K (p : Blk → Prop) (σ : (s.alg b).C → Yc) : ee b K p σ = ee b K' p σ := by unfold ee; rw [fin_K (K' := K'), Ph_K (K' := K')]
lemma tt_K (p : Blk → Prop) (σ : (s.alg b).C → Yc) : tt b K p σ = tt b K' p σ := by unfold tt; rw [fin_K (K' := K')]
lemma hh_K {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W) (p : Blk → Prop) (σ : (s.alg b).C → Yc) : hh b K W p σ = hh b K' W p σ := by
  rw [hh_eq b K hW, hh_eq b K' hW, Ef_K (K' := K')]
  exact Finset.sum_congr rfl fun c _ => by rw [pre_K (K' := K')]

/-! ### 大的涨落 -/

/-- 大的原来的噪声。 -/
noncomputable def m1f (b : Sm) (c : (s.alg b).C) (y : Yc) : ℝ := if s.ϱ < s.D.om s.L (s.N + 2) c.1 y.1 then s.D.om s.L (s.N + 2) c.1 y.1 ^ 2 else 0

lemma m1f_nonneg (c : (s.alg b).C) (y : Yc) : 0 ≤ m1f b c y := by unfold m1f; split_ifs <;> positivity

lemma m1f_int (c : (s.alg b).C) : Integrable (m1f b c) γY :=
  ((om_pow_int s.D (L3 s) (s.N + 2) c.1 2).comp_fst (stdγ ℕ)).mono' (Measurable.ite (measurableSet_lt measurable_const (om_ms1 _)) ((om_ms1 _).pow_const 2) measurable_const).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (m1f_nonneg c y)]; unfold m1f; split_ifs <;> [exact le_rfl; positivity])

/-- 指数。 -/
noncomputable def lam (s : SD) : ℝ := s.D.lam0 s.L (s.N + 2)

lemma lam_pos : 0 < lam s := s.D.lam0_pos s.odd.pos _

/-- 大涨落的概率的界。 -/
noncomputable def qϱ (s : SD) : ℝ := 2 * nw (s.N + 2) * Real.exp (-(lam s / 2 * s.ϱ ^ 2))

lemma qϱ_pos : 0 < qϱ s := by have := nw_pos (s.N + 2); unfold qϱ; positivity

/-- 不正则的程度 `≥ 1` 时有大的涨落。 -/
lemma p_big (c : Blk) (y : Yc) (h : 1 ≤ s.p c y) : (s.ϱ < s.D.om s.L (s.N + 2) c y.1 ∨ s.ϱ < s.D.om s.L (s.N + 2) c y.2) ∧
    (s.L : ℝ) ^ (3 * s.p c y) ≤ (s.L : ℝ) ^ 3 / s.ϱ ^ 2 * ((if s.ϱ < s.D.om s.L (s.N + 2) c y.1 then s.D.om s.L (s.N + 2) c y.1 ^ 2 else 0) +
      (if s.ϱ < s.D.om s.L (s.N + 2) c y.2 then s.D.om s.L (s.N + 2) c y.2 ^ 6 else 0)) := by
  have hL := s.L1
  have hL0 := s.L0
  have hϱ := s.ϱ1
  have hϱ0 : 0 < s.ϱ := by linarith
  set u := s.D.om s.L (s.N + 2) c y.1 with hu
  set w := s.D.om s.L (s.N + 2) c y.2 with hw
  have hp : s.p c y = max (lp s.L s.ϱ (5 / 3) u) (lp s.L s.ϱ (1 / 2) w) := rfl
  have n1 : 0 ≤ if s.ϱ < u then u ^ 2 else 0 := by split_ifs <;> positivity
  have n2 : 0 ≤ if s.ϱ < w then w ^ 6 else 0 := by split_ifs <;> positivity
  have a1 : 1 ≤ lp s.L s.ϱ (5 / 3) u → s.ϱ < u ∧ (s.L : ℝ) ^ (3 * lp s.L s.ϱ (5 / 3) u) ≤ (s.L : ℝ) ^ 3 / s.ϱ ^ 2 * u ^ 2 := fun h1 => by
    obtain ⟨h2, h3⟩ := lp_big hL hϱ0 (by norm_num) u h1
    refine ⟨h2, h3.trans ?_⟩
    have h4 : 1 ≤ u / s.ϱ := (one_le_div hϱ0).2 h2.le
    have h5 : (u / s.ϱ) ^ ((3 : ℝ) / (5 / 3)) ≤ (u / s.ϱ) ^ 2 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
    calc _ ≤ (s.L : ℝ) ^ 3 * (u / s.ϱ) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by rw [div_pow]; ring
  have a2 : 1 ≤ lp s.L s.ϱ (1 / 2) w → s.ϱ < w ∧ (s.L : ℝ) ^ (3 * lp s.L s.ϱ (1 / 2) w) ≤ (s.L : ℝ) ^ 3 / s.ϱ ^ 2 * w ^ 6 := fun h1 => by
    obtain ⟨h2, h3⟩ := lp_big hL hϱ0 (by norm_num) w h1
    refine ⟨h2, h3.trans ?_⟩
    have h5 : (w / s.ϱ) ^ ((3 : ℝ) / (1 / 2)) = (w / s.ϱ) ^ 6 := by
      rw [← Real.rpow_natCast]; congr 1; norm_num
    have hw0 : 0 < w := by linarith
    have h6 : w ^ 6 / s.ϱ ^ 6 ≤ w ^ 6 / s.ϱ ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hϱ (by norm_num))
    rw [h5, div_pow]
    calc _ ≤ (s.L : ℝ) ^ 3 * (w ^ 6 / s.ϱ ^ 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have hc : 0 ≤ (s.L : ℝ) ^ 3 / s.ϱ ^ 2 := by positivity
  rw [hp] at h ⊢
  rcases le_total (lp s.L s.ϱ (5 / 3) u) (lp s.L s.ϱ (1 / 2) w) with h1 | h1
  · rw [max_eq_right h1] at h ⊢
    obtain ⟨h2, h3⟩ := a2 h
    refine ⟨Or.inr h2, h3.trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    rw [if_pos h2]; linarith
  · rw [max_eq_left h1] at h ⊢
    obtain ⟨h2, h3⟩ := a1 h
    refine ⟨Or.inl h2, h3.trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    rw [if_pos h2]; linarith

lemma fg_le (c : (s.alg b).C) (y : Yc) : fg b K c y ≤ m1f b c y + f2 b c y := by
  have h1 := m1f_nonneg c y; have h2 := f2_nonneg b c y
  unfold fg
  split_ifs with h
  · by_cases h3 : s.ϱ < s.D.om s.L (s.N + 2) c.1 y.1
    · have : m1f b c y = s.D.om s.L (s.N + 2) c.1 y.1 ^ 2 := if_pos h3
      linarith
    · have h4 := (p_big c.1 y h.2).1.resolve_left h3
      have : f2 b c y = s.D.om s.L (s.N + 2) c.1 y.2 ^ 6 := if_pos h4
      have h5 := s.ϱ1
      have h6 : s.D.om s.L (s.N + 2) c.1 y.1 ^ 2 ≤ s.ϱ ^ 2 := pow_le_pow_left₀ (s.D.om_nonneg _ _ _) (not_lt.1 h3) 2
      have h7 : s.ϱ ^ 2 ≤ s.ϱ ^ 6 := pow_le_pow_right₀ h5 (by norm_num)
      have h8 : s.ϱ ^ 6 ≤ s.D.om s.L (s.N + 2) c.1 y.2 ^ 6 := pow_le_pow_left₀ (by linarith) h4.le 6
      linarith
  · linarith

end

end FC

end Flow

end ConformalPhi4
