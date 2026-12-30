/-
命题 15.10：自由能的下界，各个量的可积性与粗界。
-/
import ConformalPhi4.EnM

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} (b : Sm) {K : SD.Cut s} (H : EH v K) {z : Pos} {ρ : ℕ} (R : Rgn K z ρ)

/-- 粗界的常数。 -/
noncomputable def Cb (v : VB s) : ℝ := (s.J * s.Cl.card) * Real.log 2 + s.Cl.card * (v.cV + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀)) + s.Cl.card * (6 * v.β)

lemma act_sub (σ : (s.alg b).C → Yc) {j : ℕ} (hj : 1 ≤ j) : act (Ωf (St b K) σ) j ⊆ s.Cl := fun Q hQ => by
  obtain ⟨h1, h2⟩ := mem_act.1 hQ
  subst h1
  refine s.mem_Cl.2 ⟨Om_le s.odd.pos hj h2, fun k => ?_⟩
  have h3 := VB.Om_Q b (S := St b K) (σ := σ) hj h2 k
  have h4 : |ctr s.L ⟨Q.lev, Q.pos⟩ k| = (s.L : ℤ) ^ Q.lev * |Q.pos k| := by
    show |(s.L : ℤ) ^ Q.lev * Q.pos k| = _
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have h5 : (1 : ℤ) ≤ (s.L : ℤ) ^ Q.lev := one_le_pow₀ (by exact_mod_cast s.odd.pos)
  have h6 : |Q.pos k| ≤ (s.L : ℤ) ^ Q.lev * |Q.pos k| := le_mul_of_one_le_left (abs_nonneg _) h5
  have h7 := side_pos s.odd.pos (⟨Q.lev, Q.pos⟩ : Blk)
  have h8 := s.hM; have h9 := s.hMc
  have := abs_nonneg (Q.pos k)
  omega

include H R in
/-- **自由能的下界。** -/
theorem Fr_lower (σ : (s.alg b).C → Yc) : v.g₀ / 2 * ee b K (InR s.L z ρ) σ ≤ Fr (v.W0 b) (Ef (St b K) σ) σ + Cb v := by
  have hS : (St b K).nxt = (s.alg b).nxt := rfl
  obtain ⟨p1, _, p3, p4, p5⟩ := v.p155 b (St b K) σ
  have r1 := reg_Phi b H hS (σ := σ)
  obtain ⟨q1, q2⟩ := p1 _ r1
  have e1 : b + ∑ c ∈ Ef (St b K) σ, s.D.Ic s.L c.1 (σ c).1 = Ph b K σ := rfl
  have f1 := v.Fr_val b hS σ σ (by rw [e1]; exact q1)
  rw [e1, q2] at f1
  have hA := A0_nonneg v
  have hg := v.g0
  have hβ := v.se.β_nonneg
  have hcard : ((fin' (St b K) σ).card : ℝ) ≤ s.Cl.card := by exact_mod_cast Finset.card_le_card (fin_sub b K σ)
  -- 真空能
  have h1 : -((s.J * s.Cl.card) * Real.log 2) ≤ v.B.EΩ (Ωf (St b K) σ) s.J := by
    rw [Bulk.EΩ, neg_le_neg_iff]
    have h2 : ∀ j ∈ Finset.range s.J, ∑ l ∈ act (Ωf (St b K) σ) (j + 1), v.B.E0 l ≤ s.Cl.card * Real.log 2 := fun j _ => by
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ => (le_abs_self _).trans (v.est.B12 l)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (act_sub b σ (by omega))) (Real.log_nonneg one_le_two)
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; ring
  -- `j`
  have hb : ∀ Y, 0 ≤ Bulk.bY v.β v.ρρ Y := fun Y => by
    have := v.se.ρ1
    unfold Bulk.bY; have : 0 < v.ρρ := by linarith
    positivity
  have h2 : -(s.Cl.card * (6 * v.β)) ≤ ∑ Y ∈ (fin' (St b K) σ).powerset, v.B.jY (Ωf (St b K) σ) v.V0 s.J Y (Ph b K σ) := by
    have h3 : ∀ Y ∈ (fin' (St b K) σ).powerset, -(∑ x ∈ fin' (St b K) σ, if Conn (Tch s.L) Y ∧ x ∈ Y then Bulk.bY v.β v.ρρ Y else 0) ≤ v.B.jY (Ωf (St b K) σ) v.V0 s.J Y (Ph b K σ) := fun Y hY => by
      have hY' := Finset.mem_powerset.1 hY
      have rm : v.B.Reg v.C₁ Y (Ph b K σ) := fun Q hQ => r1 Q (hY' hQ)
      have h0 : 0 ≤ ∑ x ∈ fin' (St b K) σ, if Conn (Tch s.L) Y ∧ x ∈ Y then Bulk.bY v.β v.ρρ Y else 0 :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hb Y; exact le_rfl]
      by_cases hc : Conn (Tch s.L) Y ∧ ∀ x ∈ Y, 1 ≤ x.lev
      · obtain ⟨x, hx⟩ := hc.1.1
        have h4 := (p4 Y hY' _ rm 0 fun x _ => by rw [map_zero]; exact zero_le_one).2
        have h5 := (Jet.norm_le_J _ _).trans h4
        have h6 : |v.B.jY (Ωf (St b K) σ) v.V0 s.J Y (Ph b K σ)| ≤ Bulk.bY v.β v.ρρ Y := by simpa [Complex.norm_real] using h5
        have h7 := Finset.single_le_sum (f := fun x => if Conn (Tch s.L) Y ∧ x ∈ Y then Bulk.bY v.β v.ρρ Y else 0)
          (fun x _ => by split_ifs <;> [exact hb Y; exact le_rfl]) (hY' hx)
        rw [if_pos ⟨hc.1, hx⟩] at h7
        linarith [(abs_le.1 h6).1]
      · rw [p3 Y hY' _ rm hc]; linarith
    refine le_trans ?_ (Finset.sum_le_sum h3)
    rw [Finset.sum_neg_distrib, neg_le_neg_iff, Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (6 * v.β) fun x hx => ?_).trans ?_
    · rw [← Finset.sum_filter]
      have h2 := p5 x
      rwa [Finset.filter_filter] at h2
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  -- 势能
  set c₀ := v.A₀ ^ 2 / (2 * v.g₀) + v.A₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have h3 : v.g₀ / 2 * ee b K (InR s.L z ρ) σ - s.Cl.card * (v.cV + c₀) ≤ ∑ x ∈ fin' (St b K) σ, v.B.Vv v.V0 x (Ph b K σ) := by
    have h4 : ∀ Q ∈ fin' (St b K) σ, (if InR s.L z ρ Q then v.g₀ / 2 * en s.D.Δ s.L (Ph b K σ) Q else 0) - (v.cV + c₀) ≤ v.B.Vv v.V0 Q (Ph b K σ) := fun Q hQ => by
      have h5 := V_lo (P := v.P) s.odd v.g0 (v.good Q.lev) Q (Ph b K σ)
      rw [v.dφ, ← v.Veq] at h5
      have h6 := en_nonneg (Δ := s.D.Δ) (L := s.L) (Ph b K σ) Q
      have h7 : 0 ≤ v.g₀ / 2 * en s.D.Δ s.L (Ph b K σ) Q := by positivity
      have h8 := v.cV0
      by_cases h9 : Q.lev = 0
      · split_ifs with h10
        · rw [lev0_V (v := v) b R (Finset.mem_filter.2 ⟨hQ, h10⟩) h9]; linarith
        · rw [Bulk.Vv, if_pos h9]; have := v.V0lo Q (Ph b K σ); linarith
      · rw [Bulk.Vv, if_neg h9]
        split_ifs <;> linarith
    refine le_trans ?_ (Finset.sum_le_sum h4)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard (by linarith [v.cV0] : 0 ≤ v.cV + c₀)
    unfold ee; linarith
  have h4 : 0 ≤ -Real.log v.κc := by
    rw [VB.κc, Real.log_exp, neg_neg]; have := v.cV0; positivity
  rw [f1, Cb, ← hc₀]
  linarith

variable {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W)

/-- `∫ W`。 -/
noncomputable def Z0 (W : ((s.alg b).C → Yc) → ℝ≥0∞) : ℝ := (Zm W ∅ 0).toReal

include hW in
lemma Z0_pos : 0 < Z0 b W := Zr_pos hW _ _

include hW in
lemma Z0_le : Z0 b W ≤ 1 := Zr_le hW _ _

lemma lint_ν {f : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W) (hf : Measurable f) : ∫⁻ σ, f σ ∂(νW b W) = ∫⁻ σ, f σ * W σ ∂(μC b) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hW.meas hf]
  exact lintegral_congr fun σ => mul_comm _ _

/-- 最终的自由能。 -/
noncomputable def F0 (b : Sm) (K : SD.Cut s) (V : ((s.alg b).C → Yc) → ℝ≥0∞) (σ : (s.alg b).C → Yc) : ℝ := Fr V (Ef (St b K) σ) σ

lemma F0_meas {V : ((s.alg b).C → Yc) → ℝ≥0∞} (hV : Wt V) : Measurable (F0 b K V) :=
  Reveal.fin_meas (S := St b K) (f := fun E σ => Fr V E σ) (fun E => Fr_meas hV E) _ ∅

include hW in
lemma F0_nonneg (σ : (s.alg b).C → Yc) : 0 ≤ F0 b K W σ := Fr_nonneg hW _ _

include hW in
/-- **链式法则。** -/
theorem chain : Integrable (hh b K W fun _ => True) (νW b W) ∧ Integrable (F0 b K W) (νW b W) ∧
    ∫ σ, hh b K W (fun _ => True) σ ∂(νW b W) + ∫ σ, F0 b K W σ ∂(νW b W) = Z0 b W * Fr W ∅ 0 := by
  have h1 := main_eq (S := St b K) hW (Fintype.card (s.alg b).C) ∅ 0
  rw [Finset.compl_empty, ← lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : (s.alg b).C → Yc)] at h1
  have m1 := hh_meas b K hW fun _ => True
  have m2 := F0_meas b (K := K) hW
  have h2 : ∫⁻ σ, ENNReal.ofReal (hh b K W (fun _ => True) σ + F0 b K W σ) ∂(νW b W) = Zm W ∅ 0 * ENNReal.ofReal (Fr W ∅ 0) := by
    have m3 : Measurable fun σ => ENNReal.ofReal (hh b K W (fun _ => True) σ + F0 b K W σ) := (m1.add m2).ennreal_ofReal
    rw [lint_ν b hW m3, ← h1]
    refine lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_add (hh_nonneg _ _ _ _) (F0_nonneg b hW _), ← hh_psum]
    simp only [if_true]; rfl
  have hfin : ∫⁻ σ, ENNReal.ofReal (hh b K W (fun _ => True) σ + F0 b K W σ) ∂(νW b W) < ⊤ := by
    rw [h2]; exact ENNReal.mul_lt_top (lt_of_le_of_lt (Zm_le hW _ _) ENNReal.one_lt_top) ENNReal.ofReal_lt_top
  have hp : ∀ σ, 0 ≤ hh b K W (fun _ => True) σ + F0 b K W σ := fun σ => add_nonneg (hh_nonneg _ _ _ _) (F0_nonneg b hW _)
  have i0 : Integrable (fun σ => hh b K W (fun _ => True) σ + F0 b K W σ) (νW b W) := by
    refine ⟨(m1.add m2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)]; exact hfin
  have i1 : Integrable (hh b K W fun _ => True) (νW b W) := i0.mono' m1.aestronglyMeasurable (ae_of_all _ fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg _ _ _ _)]; linarith [F0_nonneg b (K := K) hW σ])
  have i2 : Integrable (F0 b K W) (νW b W) := i0.mono' m2.aestronglyMeasurable (ae_of_all _ fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (F0_nonneg b hW _)]; linarith [hh_nonneg b K (W := W) (fun _ => True) σ])
  refine ⟨i1, i2, ?_⟩
  rw [← integral_add i1 i2]
  have h3 := ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ hp)
  rw [h2] at h3
  have h4 := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_ofReal (integral_nonneg hp), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Fr_nonneg hW _ _)] at h4
  exact h4

end

end FC

end Flow

end ConformalPhi4
