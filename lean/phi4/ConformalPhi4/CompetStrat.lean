/-
引理 15.9(a)：竞争者的数据确实给出揭示的规则（适应、可测），即 `Reveal.Strat` 的一个元素。
-/
import ConformalPhi4.Compet2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg

lemma ml_meas (a : Sm) : Measurable (ml a) := meas_iff.2 fun y => (ev_meas_at y).const_mul _

lemma cvl_meas {ρ : Sm} (hρ : Cs ρ) : Measurable (cvl ρ) := by
  refine meas_iff.2 fun x => ?_
  simp only [cvl_apply hρ]
  have h1 : Measurable fun q : Sm × E3 => (ρ : E3 → ℝ) q.2 * (q.1 : E3 → ℝ) (x - q.2) := by
    have a1 := (sm_cont ρ).measurable
    have a2 : Measurable fun q : Sm × E3 => (q.1 : E3 → ℝ) (x - q.2) := joint_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    exact (a1.comp measurable_snd).mul a2
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

instance : MeasurableSub₂ Sm := ⟨by
  have : (fun p : Sm × Sm => p.1 - p.2) = fun p => p.1 + -p.2 := funext fun p => sub_eq_add_neg _ _
  rw [this]; exact measurable_fst.add measurable_snd.neg⟩

lemma it_meas (D : CD) (L i : ℕ) : ∀ q, Measurable (D.it L i q)
  | 0 => measurable_id
  | q + 1 => (it_meas D L i q).sub ((cvl_meas (D.alf_cpt _)).comp (it_meas D L i q))

lemma vec_meas (D : CD) {L : ℕ} (hL : 0 < L) (c : Blk) (w : CD.HW) : Measurable fun f : Sm => ⟪w, D.vec hL c f⟫ := by
  have h0 : ∀ f : Sm, ⟪w, D.vec hL c f⟫ = ∫ p, D.vf L c f p * (w : ℝ × E3 → ℝ) p := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(D.vf_mem hL c (sm_cont f)).coeFn_toLp] with p a1
    rw [CD.vec, a1]; rw [real_inner_eq_re_inner ℝ]; simp
  simp only [h0]
  have hm : MeasurableSet (CD.T2 L c.lev ×ˢ CD.Qh L c) := (CD.T2_meas _).prod (CD.Qh_meas _)
  have h1 : Measurable fun q : Sm × (ℝ × E3) => D.vf L c q.1 q.2 := by
    simp only [CD.vf_eq]
    have : (fun q : Sm × (ℝ × E3) => (CD.T2 L c.lev ×ˢ CD.Qh L c).indicator (fun p => D.bet L c.lev * (q.1 : E3 → ℝ) p.2) q.2) =
        (univ ×ˢ (CD.T2 L c.lev ×ˢ CD.Qh L c) : Set (Sm × (ℝ × E3))).indicator fun q => D.bet L c.lev * (q.1 : E3 → ℝ) q.2.2 := by
      funext q
      by_cases h : q.2 ∈ CD.T2 L c.lev ×ˢ CD.Qh L c
      · rw [indicator_of_mem h, indicator_of_mem (Set.mem_prod.2 ⟨mem_univ _, h⟩)]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (Set.mem_prod.1 h').2]
    rw [this]
    exact ((joint_meas.comp (measurable_fst.prodMk measurable_snd.snd)).const_mul _).indicator (MeasurableSet.univ.prod hm)
  have h2 : Measurable fun q : Sm × (ℝ × E3) => D.vf L c q.1 q.2 * (w : ℝ × E3 → ℝ) q.2 :=
    h1.mul ((Lp.stronglyMeasurable w).measurable.comp measurable_snd)
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

namespace Cpt

variable {A : Alg} {T : A.Sta} (X : Cpt A T)

open Classical in
section

lemma Fc_meas (c : Blk) : Measurable (X.Fc c) := (ml_meas _).comp (X.D.Ic_meas c)

lemma g1_meas (d c : A.C) (w : CD.HW) : Measurable fun y : Yc => ⟪w, X.g1 d c y⟫ := by
  have h1 : (fun y : Yc => ⟪w, X.g1 d c y⟫) = fun y => if d.1.lev < c.1.lev ∧ c.1.lev ≤ d.1.lev + mc c y then
      ⟪w, X.D.vec A.odd.pos d.1 (X.D.it A.L c.1.lev (c.1.lev - (d.1.lev + 1)) (X.Fc c.1 y.1))⟫ else 0 := by
    funext y; unfold g1; split_ifs
    · rfl
    · exact inner_zero_right _
  rw [h1]
  refine Measurable.ite ?_ ((vec_meas X.D A.odd.pos d.1 w).comp ((it_meas X.D _ _ _).comp ((X.Fc_meas c.1).comp measurable_fst))) measurable_const
  have h2 : {y : Yc | d.1.lev < c.1.lev ∧ c.1.lev ≤ d.1.lev + mc c y} =
      ⋃ n : ℕ, {y | A.p c.1 y = n} ∩ {_y | d.1.lev < c.1.lev ∧ c.1.lev ≤ d.1.lev + min n (c.1.lev - 1)} := by
    ext y; simp [mc]
  rw [h2]
  exact MeasurableSet.iUnion fun n => (A.p_meas _ n).inter (MeasurableSet.const _)

lemma gv_meas (E : Finset A.C) (d : A.C) (w : CD.HW) : Measurable fun σ : A.C → Yc => ⟪w, X.gv E σ d⟫ := by
  have h1 : (fun σ : A.C → Yc => ⟪w, X.gv E σ d⟫) = fun σ => -(∑ c ∈ E, ⟪w, X.g1 d c (σ c)⟫ + ∑ Q ∈ T.Cs, ⟪w, X.g2 d Q⟫) := by
    funext σ; rw [gv, inner_neg_right, inner_add_right, inner_sum, inner_sum]
  rw [h1]
  exact ((Finset.measurable_sum _ fun c _ => (X.g1_meas d c w).comp (measurable_pi_apply c)).add_const _).neg

/-- **竞争者的揭示规则。** -/
noncomputable def strat : Strat A.C where
  nxt := A.nxt
  a c := X.ac c.1
  b c := X.bc c.1
  g E σ d := lsv (X.gv E σ d)
  nxt_new E σ c h := (mem_cand.1 (pick_some h).1).1
  nxt_dep E σ τ h := nxt_dep h
  g_dep E σ τ h := by
    funext d; unfold gv
    rw [Finset.sum_congr rfl fun c hc => by rw [h c hc]]
  nxt_meas E o := nxt_meas E o
  g_meas E d := measurable_pi_iff.2 fun n => X.gv_meas E d _
  gn_meas E d := by
    refine Real.continuous_sqrt.measurable.comp ?_
    refine measurable_of_tendsto_metrizable (f := fun n σ => ∑ k ∈ Finset.range n, ⟪fb k, X.gv E σ d⟫ ^ 2)
      (fun n => Finset.measurable_sum _ fun k _ => (X.gv_meas E d _).pow_const 2) (tendsto_pi_nhds.2 fun σ => ?_)
    exact (fb_par (X.gv E σ d)).summable.hasSum.tendsto_sum_nat
  g_zero E σ d h := by
    rw [lsv_norm, norm_eq_zero] at h
    funext n
    show ⟪fb n, X.gv E σ d⟫ = 0
    rw [h, inner_zero_right]
  ab c := X.ab _
  b1 c h := X.b1 _ h

lemma strat_comp : X.Comp X.strat := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

end

end Cpt

end FC

end Flow

end ConformalPhi4
