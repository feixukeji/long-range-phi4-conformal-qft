/-
命题 15.10：各个随机量的定义、可测性与可积性。
-/
import ConformalPhi4.EnD
import ConformalPhi4.RevealSumP

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

/-! ### 一个胞腔 -/

/-- 范数的各阶矩有限。 -/
lemma om_pow_int (D : CD) {L : ℕ} (hL : 3 ≤ L) (N : ℕ) (c : Blk) (k : ℕ) : Integrable (fun ξ => D.om L N c ξ ^ k) (stdγ ℕ) := by
  have h0 := D.lam0_pos (by omega : 0 < L) N
  set lam := D.lam0 L N with hlam
  have hm : Measurable (D.om L N c) := D.om_meas _ c
  have h1 : Integrable (fun ξ => Real.exp (lam * D.om L N c ξ ^ 2)) (stdγ ℕ) := by
    refine ⟨((hm.pow_const 2).const_mul _).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_of_eq ?_) ((D.om_exp hL N c).trans_lt ENNReal.ofReal_lt_top)
    exact lintegral_congr fun ξ => by rw [Real.norm_eq_abs, Real.abs_exp]
  refine Integrable.mono' ((h1.const_mul (k.factorial / lam ^ k)).add (integrable_const 1)) (hm.pow_const k).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  set x := D.om L N c ξ
  rw [Real.norm_eq_abs, abs_pow]
  have h2 := Real.pow_div_factorial_le_exp (x := lam * x ^ 2) (by positivity) k
  have h3 : (|x|) ^ k ≤ 1 + (x ^ 2) ^ k := by
    rcases le_total |x| 1 with h | h
    · have := pow_le_one₀ (abs_nonneg x) h (n := k)
      have : 0 ≤ (x ^ 2) ^ k := by positivity
      linarith
    · have e : (x ^ 2) ^ k = |x| ^ k * |x| ^ k := by rw [← sq_abs, ← pow_mul, ← pow_add]; congr 1; ring
      have := one_le_pow₀ h (n := k)
      rw [e]; nlinarith
  have h4 : (x ^ 2) ^ k ≤ k.factorial / lam ^ k * Real.exp (lam * x ^ 2) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  exact h3.trans (by show _ ≤ k.factorial / lam ^ k * Real.exp (lam * x ^ 2) + 1; linarith)

lemma en_meas (Δ : ℝ) (L : ℕ) (Q : Blk) : Measurable fun φ : Sm => en Δ L φ Q := by
  have h1 : Measurable fun q : Sm × E3 => (q.1 : E3 → ℝ) q.2 ^ 4 := joint_meas.pow_const 4
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Qh L Q))).measurable.const_mul _

variable {s : SD} (v : VB s) (b : Sm) (K : SD.Cut s)

/-- 胞腔的噪声的空间。 -/
noncomputable abbrev μC (b : Sm) : Measure ((s.alg b).C → Yc) := Measure.pi fun _ => γY

/-- 权对应的有限测度。 -/
noncomputable abbrev νW (b : Sm) (W : ((s.alg b).C → Yc) → ℝ≥0∞) : Measure ((s.alg b).C → Yc) := (μC b).withDensity W

variable {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W)

include hW in
lemma νW_le : νW b W ≤ μC b := by
  calc νW b W ≤ (μC b).withDensity 1 := withDensity_mono (ae_of_all _ hW.le_one)
    _ = _ := withDensity_one

include hW in
lemma νW_fin : IsFiniteMeasure (νW b W) := ⟨lt_of_le_of_lt (νW_le b hW univ) (measure_lt_top _ _)⟩

/-- 场。 -/
noncomputable abbrev Ph (b : Sm) (K : SD.Cut s) (σ : (s.alg b).C → Yc) : Sm := (SD.cpt K b).Phi (St b K) σ

lemma Ph_meas : Measurable (Ph b K) := by
  have h : ∀ E : Finset (s.alg b).C, Measurable fun σ : (s.alg b).C → Yc => b + ∑ c ∈ E, s.D.Ic s.L c.1 (σ c).1 := fun E =>
    (Finset.measurable_sum _ fun c _ => (s.D.Ic_meas _).comp (measurable_fst.comp (measurable_pi_apply c))).const_add _
  exact Reveal.fin_meas (S := St b K) (f := fun E σ => b + ∑ c ∈ E, s.D.Ic s.L c.1 (σ c).1) h _ ∅

/-- 终块的集合的可测性。 -/
lemma Om_ms (j : ℕ) (a : Pos) : MeasurableSet {σ | a ∈ Ωf (St b K) σ j} := by
  have h : ∀ E : Finset (s.alg b).C, Measurable fun σ : (s.alg b).C → Yc => a ∈ (s.alg b).Ω E σ j := fun E => measurable_to_prop (by
    convert Ω_meas (A := s.alg b) E j a using 1; ext σ; simp)
  have := Reveal.fin_meas (S := St b K) (f := fun E σ => a ∈ (s.alg b).Ω E σ j) h (Fintype.card (s.alg b).C) ∅
  exact measurableSet_setOfPred.2 this

lemma fin_ms (Q : Blk) : MeasurableSet {σ | Q ∈ fin' (St b K) σ} := by
  have : {σ | Q ∈ fin' (St b K) σ} = {_σ | Q.lev ≤ s.J} ∩ ({σ | Q.pos ∈ Ωf (St b K) σ Q.lev} ∩ {σ | par s.L Q.pos ∈ Ωf (St b K) σ (Q.lev + 1)}ᶜ) := by
    ext σ; exact mem_fin'
  rw [this]
  exact (MeasurableSet.const _).inter ((Om_ms b K _ _).inter (Om_ms b K _ _).compl)

lemma Ef_ms (c : (s.alg b).C) : MeasurableSet {σ | c ∈ Ef (St b K) σ} := by
  have h : ∀ E : Finset (s.alg b).C, Measurable fun _σ : (s.alg b).C → Yc => c ∈ E := fun E => measurable_const
  exact measurableSet_setOfPred.2 (Reveal.fin_meas (S := St b K) (f := fun E _ => c ∈ E) h (Fintype.card (s.alg b).C) ∅)

/-- 终块都在 `Cl` 中。 -/
lemma fin_sub (σ : (s.alg b).C → Yc) : fin' (St b K) σ ⊆ s.Cl := fun Q hQ => by
  obtain ⟨h1, h2⟩ := mem_fin'.1 hQ
  rcases Nat.eq_zero_or_pos Q.lev with h0 | h0
  · refine s.mem_Cl.2 ⟨h1, fun k => ?_⟩
    have h3 : Q.pos ∈ Ωf (St b K) σ 0 := by have := h2.1; rwa [h0] at this
    have h4 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (show Q.pos ∈ s.Bx from h3) k)
    have h5 := s.hMc
    rw [abs_le]; omega
  · exact fin_Cl b h2 h0

/-! ### 各个量 -/

/-- 已揭示的胞腔的条件相对熵，限制在 `p` 上。 -/
noncomputable def hh (W : ((s.alg b).C → Yc) → ℝ≥0∞) (p : Blk → Prop) (σ : (s.alg b).C → Yc) : ℝ :=
  ((St b K).psum (fun E σ c => if p c.1 then ENNReal.ofReal (hc W E σ c) else 0) σ (Fintype.card (s.alg b).C) ∅).toReal

/-- 终块的能量。 -/
noncomputable def ee (p : Blk → Prop) (σ : (s.alg b).C → Yc) : ℝ := ∑ Q ∈ (fin' (St b K) σ).filter p, en s.D.Δ s.L (Ph b K σ) Q

/-- 终块的个数。 -/
noncomputable def tt (p : Blk → Prop) (σ : (s.alg b).C → Yc) : ℝ := ((fin' (St b K) σ).filter p).card

/-- 已揭示的胞腔中的和。 -/
noncomputable def sE (p : Blk → Prop) (f : (s.alg b).C → Yc → ℝ) (σ : (s.alg b).C → Yc) : ℝ := ∑ c ∈ (Ef (St b K) σ).filter (fun c => p c.1), f c (σ c)

lemma ee_nonneg (p : Blk → Prop) (σ : (s.alg b).C → Yc) : 0 ≤ ee b K p σ := Finset.sum_nonneg fun _ _ => en_nonneg _ _

lemma hh_nonneg (p : Blk → Prop) (σ : (s.alg b).C → Yc) : 0 ≤ hh b K W p σ := ENNReal.toReal_nonneg

lemma fin_filter (p : Blk → Prop) (σ : (s.alg b).C → Yc) : (fin' (St b K) σ).filter p = (s.Cl.filter p).filter fun Q => Q ∈ fin' (St b K) σ := by
  ext Q
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨⟨fin_sub b K σ h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

lemma ee_meas (p : Blk → Prop) : Measurable (ee b K p) := by
  have h : ee b K p = fun σ => ∑ Q ∈ s.Cl.filter p, {σ | Q ∈ fin' (St b K) σ}.indicator (fun σ => en s.D.Δ s.L (Ph b K σ) Q) σ := by
    funext σ
    rw [ee, fin_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun Q _ => by rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
  rw [h]
  exact Finset.measurable_sum _ fun Q _ => ((en_meas _ _ Q).comp (Ph_meas b K)).indicator (fin_ms b K Q)

lemma tt_meas (p : Blk → Prop) : Measurable (tt b K p) := by
  have h : tt b K p = fun σ => ∑ Q ∈ s.Cl.filter p, {σ | Q ∈ fin' (St b K) σ}.indicator (fun _ => (1 : ℝ)) σ := by
    funext σ
    rw [tt, fin_filter, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun Q _ => by rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
  rw [h]
  exact Finset.measurable_sum _ fun Q _ => measurable_const.indicator (fin_ms b K Q)

lemma sE_eq (p : Blk → Prop) (f : (s.alg b).C → Yc → ℝ) : sE b K p f = fun σ => ∑ c ∈ Finset.univ.filter (fun c : (s.alg b).C => p c.1), {σ | c ∈ Ef (St b K) σ}.indicator (fun σ => f c (σ c)) σ := by
  funext σ
  have : (Ef (St b K) σ).filter (fun c => p c.1) = (Finset.univ.filter fun c : (s.alg b).C => p c.1).filter fun c => c ∈ Ef (St b K) σ := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  rw [sE, this, Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl

lemma sE_meas (p : Blk → Prop) {f : (s.alg b).C → Yc → ℝ} (hf : ∀ c, Measurable (f c)) : Measurable (sE b K p f) := by
  rw [sE_eq]
  exact Finset.measurable_sum _ fun c _ => ((hf c).comp (measurable_pi_apply c)).indicator (Ef_ms b K c)

/-- 可积性：每个胞腔的量可积。 -/
lemma sE_int (p : Blk → Prop) {f : (s.alg b).C → Yc → ℝ} (hf : ∀ c, Integrable (f c) γY) : Integrable (sE b K p f) (μC b) := by
  rw [sE_eq]
  refine integrable_finsetSum _ fun c _ => ?_
  exact ((measurePreserving_eval (fun _ : (s.alg b).C => γY) c).integrable_comp_of_integrable (hf c)).indicator (Ef_ms b K c)

lemma psum_all (ψ : Finset (s.alg b).C → ((s.alg b).C → Yc) → (s.alg b).C → ℝ≥0∞) (σ : (s.alg b).C → Yc) :
    (St b K).psum ψ σ (Fintype.card (s.alg b).C) ∅ = ∑ c ∈ Ef (St b K) σ, ψ (pre (St b K) σ c) σ c := by
  rw [Strat.psum, Finset.sdiff_empty]; rfl

/-- 只依赖本胞腔的和。 -/
lemma sE_psum (p : Blk → Prop) {f : (s.alg b).C → Yc → ℝ} (hf : ∀ c y, 0 ≤ f c y) (σ : (s.alg b).C → Yc) :
    (St b K).psum (fun _ σ c => if p c.1 then ENNReal.ofReal (f c (σ c)) else 0) σ (Fintype.card (s.alg b).C) ∅ = ENNReal.ofReal (sE b K p f σ) := by
  rw [psum_all, sE, ENNReal.ofReal_sum_of_nonneg fun c _ => hf c _, Finset.sum_filter]

lemma hh_psum (p : Blk → Prop) (σ : (s.alg b).C → Yc) :
    (St b K).psum (fun E σ c => if p c.1 then ENNReal.ofReal (hc W E σ c) else 0) σ (Fintype.card (s.alg b).C) ∅ = ENNReal.ofReal (hh b K W p σ) := by
  rw [hh, ENNReal.ofReal_toReal]
  rw [psum_all]
  exact ENNReal.sum_ne_top.2 fun c _ => by split_ifs <;> simp

include hW in
lemma hh_eq (p : Blk → Prop) (σ : (s.alg b).C → Yc) : hh b K W p σ = ∑ c ∈ (Ef (St b K) σ).filter (fun c => p c.1), hc W (pre (St b K) σ c) σ c := by
  have h1 : ∀ c ∈ (Ef (St b K) σ).filter (fun c => p c.1), 0 ≤ hc W (pre (St b K) σ c) σ c := fun c hc =>
    hc_nonneg hW (pre_spec (S := St b K) rfl (Finset.mem_filter.1 hc).1).1 σ
  rw [hh, psum_all, ← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg h1, ENNReal.toReal_ofReal (Finset.sum_nonneg h1)]

include hW in
lemma hh_meas (p : Blk → Prop) : Measurable (hh b K W p) := by
  refine (psum_meas ⟨fun E c => ?_, fun E c σ τ h => by
    rw [hc_dep hW fun d hd => h d (Finset.mem_insert_of_mem hd)]⟩ _ _).ennreal_toReal
  split_ifs
  · exact (hc_meas hW E c).ennreal_ofReal
  · exact measurable_const

end

end FC

end Flow

end ConformalPhi4
