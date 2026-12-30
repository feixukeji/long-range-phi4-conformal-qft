/-
命题 15.10：能量不等式（对固定的最粗的场）的主要一步。
-/
import ConformalPhi4.EnE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {K : SD.Cut s} (H : EH v K) {z : Pos} {ρ₀ ρ : ℕ} (R : Rgn K z ρ) (I : Inn K z ρ₀ ρ)
variable {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ)

include hW in
lemma hh_split (p : Blk → Prop) (σ : (s.alg b).C → Yc) : hh b K W (fun _ => True) σ = hh b K W p σ + hh b K W (fun Q => ¬ p Q) σ := by
  rw [hh_eq b K hW, hh_eq b K hW, hh_eq b K hW, Finset.sum_filter_add_sum_filter_not]
  refine Finset.sum_congr ?_ fun c _ => rfl
  ext c; simp only [Finset.mem_filter, and_true]

/-- 补偿的能量。 -/
noncomputable def Gg (b : Sm) (K : SD.Cut s) (σ : (s.alg b).C → Yc) : ℝ := ∑ d ∈ Ef (St b K) σ, ‖(SD.cpt K b).gv (pre (St b K) σ d) σ d‖ ^ 2

lemma U1_eq (σ : (s.alg b).C → Yc) : U1 b K σ = sE b K (fun _ => True) (f1 b K) σ := by
  rw [U1, sE]
  refine Finset.sum_congr ?_ fun c _ => rfl
  ext c; simp only [Finset.mem_filter, and_true]

lemma U2_eq (σ : (s.alg b).C → Yc) : U2 b K z ρ σ = sE b K (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) (f2 b) σ := rfl

include R I in
lemma Gg_le (σ : (s.alg b).C → Yc) : Gg b K σ ≤ cg b K * (sE b K (Rng s z ρ₀ ρ) (fg b K) σ + G3 b K) := by
  refine ((SD.ok K b).g_sum (S := St b K) (σ := σ) rfl).trans (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) le_rfl) (cg_nonneg b K))
  rw [Finset.sum_filter, sE, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  by_cases h : (SD.cpt K b).Rg c.1
  · have h1 : Rng s z ρ₀ ρ c.1 := ⟨InR_nm R ((Rg_near b (s.mem_Cl.1 c.2).1 h).trans (by have := pwp s; linarith)), fun h2 => In2 b I (s.mem_Cl.1 c.2).1 h2 h⟩
    rw [if_pos h1]; rfl
  · simp only [fg, h, false_and, if_false, ite_self]

include H R I hW hle in
/-- **能量不等式。** -/
theorem E1 : ∫ σ, hh b K W (InR s.L z ρ₀) σ ∂(νW b W) + v.g₀ / 2 * ∫ σ, ee b K (InR s.L z ρ₀) σ ∂(νW b W) ≤
    ∫ σ, hh b K W (Rng s z ρ₀ ρ) σ ∂(νW b W) + 128 * v.A₀ * ∫ σ, ee b K (Rng s z ρ₀ ρ) σ ∂(νW b W) + c3 v * ∫ σ, tt b K (InR s.L z ρ) σ ∂(νW b W) +
      cg b K * (∫ σ, sE b K (Rng s z ρ₀ ρ) (fg b K) σ ∂(νW b W) + G3 b K * Z0 b W) +
      2 * v.A₀ * c4 s * (∫ σ, sE b K (fun _ => True) (f1 b K) σ ∂(νW b W) + ∫ σ, sE b K (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) (f2 b) σ ∂(νW b W) + U3 b K * Z0 b W) +
      Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) := by
  haveI := νW_fin b hW
  have hV := v.W0_wt b
  have hg := v.g0
  have hA := A0_nonneg v
  -- 可积性
  have i1 := hh_ν (b := b) (K := K) hW fun Q => ¬ InR s.L z ρ₀ Q
  have i2 := hh_ν (b := b) (K := K) hW (Rng s z ρ₀ ρ)
  have i3 := hh_ν (b := b) (K := K) hW (InR s.L z ρ₀)
  have i4 := F0V_ν (v := v) (K := K) hW hle
  have i5 := ee_ν H R hW hle (Rng s z ρ₀ ρ) fun Q h => h.1
  have i6 := ee_ν H R hW hle (InR s.L z ρ₀) fun Q h k => (h k).trans (by exact_mod_cast I.le)
  have i7 := tt_ν (b := b) (K := K) hW (InR s.L z ρ)
  have i8 := sE_ν (b := b) (K := K) hW (Rng s z ρ₀ ρ) (fg_int b K)
  have i9 := sE_ν (b := b) (K := K) hW (fun _ => True) (f1_int b K)
  have i10 := sE_ν (b := b) (K := K) hW (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) (f2_int b)
  have i0 := hh_ν (b := b) (K := K) hW fun _ => True
  -- 右边的函数
  set g : ((s.alg b).C → Yc) → ℝ := fun σ => hh b K W (fun Q => ¬ InR s.L z ρ₀ Q) σ + hh b K W (Rng s z ρ₀ ρ) σ + cg b K * (sE b K (Rng s z ρ₀ ρ) (fg b K) σ + G3 b K) +
    F0 b K (v.W0 b) σ + 128 * v.A₀ * ee b K (Rng s z ρ₀ ρ) σ + c3 v * tt b K (InR s.L z ρ) σ +
    2 * v.A₀ * c4 s * (sE b K (fun _ => True) (f1 b K) σ + sE b K (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) (f2 b) σ + U3 b K) - v.g₀ / 2 * ee b K (InR s.L z ρ₀) σ with hgdef
  have ig : Integrable g (νW b W) := by
    have a1 := (i8.add (integrable_const (G3 b K))).const_mul (cg b K)
    have a2 := ((i9.add i10).add (integrable_const (U3 b K))).const_mul (2 * v.A₀ * c4 s)
    exact ((((((i1.add i2).add a1).add i4).add (i5.const_mul _)).add (i7.const_mul _)).add a2).sub (i6.const_mul _)
  have hptw : ∀ σ, Dok b σ → 0 ≤ g σ ∧ (St b K).psum ((St b K).cost W) σ (Fintype.card (s.alg b).C) ∅ +
      ENNReal.ofReal (Fr (v.W0 b) ((St b K).finA σ (Fintype.card (s.alg b).C) ∅) ((St b K).om' σ)) ≤ ENNReal.ofReal (g σ) := fun σ hσ => by
    have h1 := Fdiff b H R hσ
    have h2 : v.g₀ / 2 * ee b K (InR s.L z ρ₀) σ ≤ v.g₀ / 2 * ∑ Q ∈ T1 b K z ρ σ, en s.D.Δ s.L ((SD.cpt K b).Phi (St b K) σ) Q := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => ?_) fun _ _ _ => en_nonneg _ _) (by positivity)
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hQ
      exact Finset.mem_filter.2 ⟨h3, fun k => (h4 k).trans (by exact_mod_cast I.le)⟩
    have h3 : 128 * v.A₀ * ∑ Q ∈ Tr b K z ρ σ, en s.D.Δ s.L ((SD.cpt K b).Phi (St b K) σ) Q ≤ 128 * v.A₀ * ee b K (Rng s z ρ₀ ρ) σ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => ?_) fun _ _ _ => en_nonneg _ _) (by positivity)
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hQ
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h3
      exact Finset.mem_filter.2 ⟨h5, h6, fun h7 => h4 (In3 I (mem_fin'.1 h5).1 h7)⟩
    have h4 := Gg_le R I σ
    have hGg : 0 ≤ Gg b K σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle' : hh b K W (fun Q => ¬ InR s.L z ρ₀ Q) σ + hh b K W (Rng s z ρ₀ ρ) σ + Gg b K σ + Fr (v.W0 b) (Ef (St b K) σ) ((St b K).om' σ) ≤ g σ := by
      rw [U1_eq, U2_eq] at h1
      have e1 : Fr (v.W0 b) (Ef (St b K) σ) σ = F0 b K (v.W0 b) σ := rfl
      have e2 : ((T1 b K z ρ σ).card : ℝ) = tt b K (InR s.L z ρ) σ := rfl
      rw [e1, e2] at h1
      rw [hgdef]
      dsimp only
      linarith
    refine ⟨le_trans (add_nonneg (add_nonneg (add_nonneg (hh_nonneg _ _ _ _) (hh_nonneg _ _ _ _)) hGg) (Fr_nonneg hV _ _)) hle', ?_⟩
    have h5 : (St b K).psum ((St b K).cost W) σ (Fintype.card (s.alg b).C) ∅ ≤
        ENNReal.ofReal (hh b K W (fun Q => ¬ InR s.L z ρ₀ Q) σ + hh b K W (Rng s z ρ₀ ρ) σ + Gg b K σ) := by
      have nn : ∀ c ∈ Ef (St b K) σ, 0 ≤ Reveal.hc W (pre (St b K) σ c) σ c := fun c hc => hc_nonneg hW (pre_spec (S := St b K) rfl hc).1 σ
      rw [psum_all, hh_eq b K hW, hh_eq b K hW, Finset.sum_filter, Finset.sum_filter, Gg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun c hc => ?_]
      · refine Finset.sum_le_sum fun c hc => (cost_le b R I hW σ hc).trans (le_of_eq ?_)
        congr
      · have := nn c hc
        split_ifs <;> positivity
    refine (add_le_add h5 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (add_nonneg (add_nonneg (hh_nonneg _ _ _ _) (hh_nonneg _ _ _ _)) hGg) (Fr_nonneg hV _ _)]
    exact ENNReal.ofReal_le_ofReal hle'
  -- 变分不等式
  have hvar := variationalQ (S := St b K) hW hV hle
  have mF := F0_meas b (K := K) hV
  have mh := hh_meas b K hW fun _ => True
  have hl : ∫⁻ σ, ENNReal.ofReal (hh b K W (fun _ => True) σ + F0 b K (v.W0 b) σ) ∂(νW b W) ≤ ∫⁻ σ, ENNReal.ofReal (g σ) ∂(νW b W) + ENNReal.ofReal (Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0)) := by
    have m3 : Measurable fun σ => ENNReal.ofReal (hh b K W (fun _ => True) σ + F0 b K (v.W0 b) σ) := (mh.add mF).ennreal_ofReal
    rw [lint_ν b hW m3]
    refine le_trans (le_of_eq (lintegral_congr fun σ => ?_)) (hvar.trans (add_le_add ?_ (le_of_eq ?_)))
    · rw [ENNReal.ofReal_add (hh_nonneg _ _ _ _) (F0_nonneg b hV _), ← hh_psum]
      simp only [if_true]; rfl
    · have ae1 := Dok_ae (s := s) b
      rw [lintegral_withDensity_eq_lintegral_mul₀' hW.meas.aemeasurable ig.1.aemeasurable.ennreal_ofReal]
      refine lintegral_mono_ae (ae1.mono fun σ hσ => ?_)
      rw [mul_comm]
      exact mul_le_mul_right (hptw σ hσ).2 _
    · rw [Z0, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW _ _))]
  have hg0 : ∀ᵐ σ ∂(νW b W), 0 ≤ g σ := (withDensity_absolutelyContinuous _ _).ae_le ((Dok_ae (s := s) b).mono fun σ hσ => (hptw σ hσ).1)
  have hδ : 0 ≤ Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) := mul_nonneg (Z0_pos b hW).le (sub_nonneg.2 (Fr_anti hW hV hle _ _))
  have i0' : Integrable (fun σ => hh b K W (fun _ => True) σ + F0 b K (v.W0 b) σ) (νW b W) := i0.add i4
  rw [← ofReal_integral_eq_lintegral_ofReal i0' (ae_of_all _ fun σ => add_nonneg (hh_nonneg _ _ _ _) (F0_nonneg b hV _)), ← ofReal_integral_eq_lintegral_ofReal ig hg0,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hg0) hδ, ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg_of_ae hg0) hδ)] at hl
  have e1 : ∫ σ, (hh b K W (fun _ => True) σ + F0 b K (v.W0 b) σ) ∂(νW b W) = ∫ σ, hh b K W (InR s.L z ρ₀) σ ∂(νW b W) + ∫ σ, hh b K W (fun Q => ¬ InR s.L z ρ₀ Q) σ ∂(νW b W) + ∫ σ, F0 b K (v.W0 b) σ ∂(νW b W) := by
    rw [integral_add i0 i4, ← integral_add i3 i1]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun σ => hh_split hW _ σ)
  have hZ : ∫ _σ, (1 : ℝ) ∂(νW b W) = Z0 b W := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Z0, Zm, Finset.compl_empty,
      lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : (s.alg b).C → Yc)]
  have hc : ∀ c : ℝ, ∫ _σ, c ∂(νW b W) = c * Z0 b W := fun c => by
    rw [← hZ, ← integral_const_mul]; simp only [mul_one]
  have e2 : ∫ σ, g σ ∂(νW b W) = ∫ σ, hh b K W (fun Q => ¬ InR s.L z ρ₀ Q) σ ∂(νW b W) + ∫ σ, hh b K W (Rng s z ρ₀ ρ) σ ∂(νW b W) +
      cg b K * (∫ σ, sE b K (Rng s z ρ₀ ρ) (fg b K) σ ∂(νW b W) + G3 b K * Z0 b W) + ∫ σ, F0 b K (v.W0 b) σ ∂(νW b W) + 128 * v.A₀ * ∫ σ, ee b K (Rng s z ρ₀ ρ) σ ∂(νW b W) +
      c3 v * ∫ σ, tt b K (InR s.L z ρ) σ ∂(νW b W) + 2 * v.A₀ * c4 s * (∫ σ, sE b K (fun _ => True) (f1 b K) σ ∂(νW b W) +
        ∫ σ, sE b K (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) (f2 b) σ ∂(νW b W) + U3 b K * Z0 b W) - v.g₀ / 2 * ∫ σ, ee b K (InR s.L z ρ₀) σ ∂(νW b W) := by
    have a1 := i8.add (integrable_const (μ := νW b W) (G3 b K))
    have a2 := (i9.add i10).add (integrable_const (μ := νW b W) (U3 b K))
    have b1 := i1.add i2
    have b2 := b1.add (a1.const_mul (cg b K))
    have b3 := b2.add i4
    have b4 := b3.add (i5.const_mul (128 * v.A₀))
    have b5 := b4.add (i7.const_mul (c3 v))
    have b6 := b5.add (a2.const_mul (2 * v.A₀ * c4 s))
    rw [← hc, ← hc, ← integral_add i8 (integrable_const _), ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i9 i10, ← integral_const_mul]
    have k1 := integral_add (i9.add i10) (integrable_const (μ := νW b W) (U3 b K))
    simp only [Pi.add_apply] at k1
    rw [← k1, ← integral_const_mul, ← integral_add i1 i2]
    have k2 := integral_add b1 (a1.const_mul (cg b K))
    have k3 := integral_add b2 i4
    have k4 := integral_add b3 (i5.const_mul (128 * v.A₀))
    have k5 := integral_add b4 (i7.const_mul (c3 v))
    have k6 := integral_add b5 (a2.const_mul (2 * v.A₀ * c4 s))
    have k7 := integral_sub b6 (i6.const_mul (v.g₀ / 2))
    simp only [Pi.add_apply] at k2 k3 k4 k5 k6 k7
    rw [← k2, ← k3, ← k4, ← k5, ← k6, ← k7]
  rw [e1, e2] at hl
  linarith

end

end FC

end Flow

end ConformalPhi4
