/-
命题 15.10：能量不等式（对固定的最粗的场）。
-/
import ConformalPhi4.EnI

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} (b : Sm) (K : SD.Cut s)

/-! ### 胞腔上的量 -/

noncomputable def f1 (c : (s.alg b).C) (y : Yc) : ℝ := if (SD.cpt K b).Rg c.1 then K.w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * s.D.om s.L (s.N + 2) c.1 y.1 ^ 4 else 0
noncomputable def f2 (c : (s.alg b).C) (y : Yc) : ℝ := if s.ϱ < s.D.om s.L (s.N + 2) c.1 y.2 then s.D.om s.L (s.N + 2) c.1 y.2 ^ 6 else 0
noncomputable def fg (c : (s.alg b).C) (y : Yc) : ℝ := if (SD.cpt K b).Rg c.1 ∧ 1 ≤ s.p c.1 y then s.D.om s.L (s.N + 2) c.1 y.1 ^ 2 else 0

lemma L3 (s : SD) : 3 ≤ s.L := by have := s.large; omega

lemma f1_nonneg (c : (s.alg b).C) (y : Yc) : 0 ≤ f1 b K c y := by unfold f1; split_ifs <;> positivity
lemma f2_nonneg (c : (s.alg b).C) (y : Yc) : 0 ≤ f2 b c y := by unfold f2; split_ifs <;> positivity
lemma fg_nonneg (c : (s.alg b).C) (y : Yc) : 0 ≤ fg b K c y := by unfold fg; split_ifs <;> positivity

lemma f1_int (c : (s.alg b).C) : Integrable (f1 b K c) γY := by
  unfold f1; split_ifs
  · exact ((om_pow_int s.D (L3 s) (s.N + 2) c.1 4).comp_fst (stdγ ℕ)).const_mul _
  · exact integrable_zero _ _ _

lemma om_ms2 (c : Blk) : Measurable fun y : Yc => s.D.om s.L (s.N + 2) c y.2 := (s.D.om_meas _ c).comp measurable_snd
lemma om_ms1 (c : Blk) : Measurable fun y : Yc => s.D.om s.L (s.N + 2) c y.1 := (s.D.om_meas _ c).comp measurable_fst

lemma f2_int (c : (s.alg b).C) : Integrable (f2 b c) γY :=
  ((om_pow_int s.D (L3 s) (s.N + 2) c.1 6).comp_snd (stdγ ℕ)).mono' (Measurable.ite (measurableSet_lt measurable_const (om_ms2 _)) ((om_ms2 _).pow_const 6) measurable_const).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f2_nonneg b c y)]; unfold f2; split_ifs <;> [exact le_rfl; positivity])

lemma fg_int (c : (s.alg b).C) : Integrable (fg b K c) γY :=
  ((om_pow_int s.D (L3 s) (s.N + 2) c.1 2).comp_fst (stdγ ℕ)).mono' (Measurable.ite ((MeasurableSet.const _).inter (s.p_meas c.1 (measurableSet_Ici (a := 1)))) ((om_ms1 _).pow_const 2) measurable_const).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fg_nonneg b K c y)]; unfold fg; split_ifs <;> [exact le_rfl; positivity])

/-- 最粗的场要补偿的部分。 -/
noncomputable def G3 : ℝ := ∑ P ∈ s.Cs.filter (fun P => (SD.cpt K b).FQ P ≠ 0 ∧ 1 ≤ s.pQ b P), s.bQ b P ^ 2

/-- 补偿的能量的常数。 -/
noncomputable def cg : ℝ := (SD.cpt K b).CGg (SD.Ce s.N)

lemma cg_nonneg : 0 ≤ cg b K := by unfold cg CGg; have := (s.alg b).odd.pos; positivity

variable {b K} (H : EH v K) {z : Pos} {ρ₀ ρ : ℕ} (R : Rgn K z ρ) (I : Inn K z ρ₀ ρ)
variable {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ)

/-! ### 可积性 -/

include hW in
lemma sE_ν (p : Blk → Prop) {f : (s.alg b).C → Yc → ℝ} (hf : ∀ c, Integrable (f c) γY) : Integrable (sE b K p f) (νW b W) :=
  (sE_int b K p hf).mono_measure (νW_le b hW)

include hW in
lemma tt_ν (p : Blk → Prop) : Integrable (tt b K p) (νW b W) := by
  haveI := νW_fin b hW
  refine Integrable.of_bound (tt_meas b K p).aestronglyMeasurable s.Cl.card (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_le_card (fin_sub b K σ)))

include hW in
lemma hh_mono {p q : Blk → Prop} (h : ∀ Q, p Q → q Q) (σ : (s.alg b).C → Yc) : hh b K W p σ ≤ hh b K W q σ := by
  rw [hh_eq b K hW, hh_eq b K hW]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, h _ (Finset.mem_filter.1 hc).2⟩) fun c hc _ => ?_
  exact hc_nonneg hW (pre_spec (S := St b K) rfl (Finset.mem_filter.1 hc).1).1 σ

include hW in
lemma hh_ν (p : Blk → Prop) : Integrable (hh b K W p) (νW b W) := by
  refine (chain b (K := K) hW).1.mono' (hh_meas b K hW p).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg _ _ _ _)]
  exact hh_mono hW (fun _ _ => trivial) σ

include hW hle in
lemma F0V_le (σ : (s.alg b).C → Yc) : F0 b K (v.W0 b) σ ≤ F0 b K W σ := Fr_anti hW (v.W0_wt b) hle _ _

include hW hle in
lemma F0V_ν : Integrable (F0 b K (v.W0 b)) (νW b W) := by
  refine (chain b (K := K) hW).2.1.mono' (F0_meas b (v.W0_wt b)).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (F0_nonneg b (v.W0_wt b) σ)]
  exact F0V_le hW hle σ

include H R hW hle in
lemma ee_ν (p : Blk → Prop) (hp : ∀ Q, p Q → InR s.L z ρ Q) : Integrable (ee b K p) (νW b W) := by
  haveI := νW_fin b hW
  have hg := v.g0
  refine (((F0V_ν (v := v) (K := K) hW hle).add (integrable_const (Cb v))).const_mul (2 / v.g₀)).mono' (ee_meas b K p).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ee_nonneg _ _ _ _)]
  have h1 := Fr_lower b H R σ
  have h2 : ee b K p σ ≤ ee b K (InR s.L z ρ) σ := Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, hp Q (Finset.mem_filter.1 hQ).2⟩) fun _ _ _ => en_nonneg _ _
  have h3 : ee b K (InR s.L z ρ) σ = 2 / v.g₀ * (v.g₀ / 2 * ee b K (InR s.L z ρ) σ) := by field_simp
  refine h2.trans ?_
  rw [h3]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma Dok_ae (b : Sm) : ∀ᵐ σ ∂(μC (s := s) b), Dok b σ := by
  refine ae_all_iff.2 fun c => ?_
  have h1 : ∀ᵐ y : Yc ∂γY, y.1 ∈ (s.D.GG s.L c.1).Dom ∧ y.2 ∈ (s.D.GG s.L c.1).Dom :=
    (measurePreserving_fst.quasiMeasurePreserving.ae (s.D.GG s.L c.1).ae_Dom).and (measurePreserving_snd.quasiMeasurePreserving.ae (s.D.GG s.L c.1).ae_Dom)
  exact (measurePreserving_eval (fun _ : (s.alg b).C => γY) c).quasiMeasurePreserving.ae h1

end

end FC

end Flow

end ConformalPhi4
