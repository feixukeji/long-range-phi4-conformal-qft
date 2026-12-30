/-
两个连续的随机场若有限维分布相同，则积分型泛函的期望相同。
-/
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace FDD

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ν : Measure E} [IsFiniteMeasureOnCompacts ν]

/-- 逼近恒等映射的简单函数。 -/
noncomputable def sg (n : ℕ) : SimpleFunc E E := SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

lemma sg_tendsto (x : E) : Tendsto (fun n => sg n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ 0) (x := x) (by simp)

variable {F : E → ℝ → V} (hF : Continuous (Function.uncurry F)) {K : Set E} (hK : IsCompact K) (hFK : ∀ x, x ∉ K → ∀ t, F x t = 0)

open Classical in
/-- 离散化的积分，只依赖有限个点的值。 -/
noncomputable def Ln (ν : Measure E) (F : E → ℝ → V) (K : Set E) (n : ℕ) (S : Finset E) (v : S → ℝ) : V :=
  ∫ x in K, ∑ p : S, (sg n ⁻¹' {(p : E)}).indicator (fun _ => F p (v p)) x ∂ν

include hF hK in
lemma Ln_meas (n : ℕ) (S : Finset E) : Measurable (Ln ν F K n S) := by
  have : IsFiniteMeasure (ν.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 : Measurable (Function.uncurry fun (v : S → ℝ) (x : E) => ∑ p : S, (sg n ⁻¹' {(p : E)}).indicator (fun _ => F p (v p)) x) := by
    refine Finset.measurable_sum _ fun p _ => ?_
    have h2 : (fun q : (S → ℝ) × E => (sg n ⁻¹' {(p : E)}).indicator (fun _ => F p (q.1 p)) q.2) = (Prod.snd ⁻¹' (sg n ⁻¹' {(p : E)})).indicator fun q : (S → ℝ) × E => F p (q.1 p) := by
      funext q; rfl
    show Measurable fun q : (S → ℝ) × E => (sg n ⁻¹' {(p : E)}).indicator (fun _ => F p (q.1 p)) q.2
    rw [h2]
    refine Measurable.indicator ?_ (measurable_snd ((sg n).measurableSet_preimage _))
    exact (hF.comp (continuous_const.prodMk continuous_id)).measurable.comp ((measurable_pi_apply p).comp measurable_fst)
  exact (h1.stronglyMeasurable.integral_prod_right (ν := ν.restrict K)).measurable

include hF hK hFK in
/-- 离散化收敛。 -/
lemma Ln_tendsto {h : E → ℝ} (hc : Continuous h) (S : ℕ → Finset E) (hS : ∀ n, ∀ x, sg n x ∈ K → sg n x ∈ S n) :
    Tendsto (fun n => Ln ν F K n (S n) fun p => h p) atTop (𝓝 (∫ x, F x (h x) ∂ν)) := by
  classical
  have hfin : IsFiniteMeasure (ν.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hH : Continuous fun x => F x (h x) := hF.comp (continuous_id.prodMk hc)
  have e1 : ∀ n, Ln ν F K n (S n) (fun p => h p) = ∫ x in K, F (sg n x) (h (sg n x)) ∂ν := fun n => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    by_cases hx : sg n x ∈ S n
    · rw [Finset.sum_eq_single (⟨sg n x, hx⟩ : S n)]
      · rw [indicator_of_mem (by simp)]
      · intro p _ hp
        refine indicator_of_notMem (fun h => hp (Subtype.ext ?_)) _
        exact (mem_singleton_iff.1 h).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hFK _ fun h' => hx (hS n x h')]
      refine Finset.sum_eq_zero fun p _ => indicator_of_notMem (fun h => hx ?_) _
      rw [mem_singleton_iff.1 h]; exact p.2
  have e2 : ∫ x, F x (h x) ∂ν = ∫ x in K, F x (h x) ∂ν := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hFK x hx _).symm
  simp only [e1]
  rw [e2]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  have hC' : ∀ x, ‖F x (h x)‖ ≤ max C 0 := fun x => by
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [hFK x hx, norm_zero]; exact le_max_right _ _
  refine tendsto_integral_of_dominated_convergence (fun _ => max C 0) (fun n => (hH.measurable.comp (sg n).measurable).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun x => hC' _)
    (ae_of_all _ fun x => (hH.tendsto x).comp (sg_tendsto x))

include hF hK hFK in
/-- **有限维分布决定积分型泛函的期望。** -/
theorem expect_eq {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → E → ℝ} {Y : Ω' → E → ℝ}
    (hXc : ∀ ω, Continuous (X ω)) (hYc : ∀ ω, Continuous (Y ω)) (hXm : ∀ x, Measurable fun ω => X ω x) (hYm : ∀ x, Measurable fun ω => Y ω x)
    (hlaw : ∀ S : Finset E, (∀ x ∈ S, x ∈ K) → P.map (fun ω (p : S) => X ω p) = Q.map (fun ω (p : S) => Y ω p))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W} (hG : Continuous G) {C : ℝ} (hGC : ∀ z, ‖G z‖ ≤ C) :
    ∫ ω, G (∫ x, F x (X ω x) ∂ν) ∂P = ∫ ω, G (∫ x, F x (Y ω x) ∂ν) ∂Q := by
  classical
  set S : ℕ → Finset E := fun n => (sg (E := E) n).range.filter (· ∈ K) with hS
  have hSK : ∀ n, ∀ x ∈ S n, x ∈ K := fun n x hx => (Finset.mem_filter.1 hx).2
  have hSm : ∀ n x, sg n x ∈ K → sg n x ∈ S n := fun n x hx => Finset.mem_filter.2 ⟨SimpleFunc.mem_range_self _ _, hx⟩
  have hGL : ∀ n, StronglyMeasurable fun v => G (Ln ν F K n (S n) v) := fun n => hG.comp_stronglyMeasurable (Ln_meas hF hK n (S n)).stronglyMeasurable
  have mX : ∀ n, Measurable fun ω (p : S n) => X ω p := fun n => measurable_pi_lambda _ fun p => hXm p
  have mY : ∀ n, Measurable fun ω (p : S n) => Y ω p := fun n => measurable_pi_lambda _ fun p => hYm p
  have e1 : ∀ n, ∫ ω, G (Ln ν F K n (S n) fun p => X ω p) ∂P = ∫ ω, G (Ln ν F K n (S n) fun p => Y ω p) ∂Q := fun n => by
    rw [← integral_map (φ := fun ω (p : S n) => X ω p) (f := fun v => G (Ln ν F K n (S n) v)) (mX n).aemeasurable (hGL n).aestronglyMeasurable,
      ← integral_map (φ := fun ω (p : S n) => Y ω p) (f := fun v => G (Ln ν F K n (S n) v)) (mY n).aemeasurable (hGL n).aestronglyMeasurable, hlaw _ (hSK n)]
  have t1 : Tendsto (fun n => ∫ ω, G (Ln ν F K n (S n) fun p => X ω p) ∂P) atTop (𝓝 (∫ ω, G (∫ x, F x (X ω x) ∂ν) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ((hGL n).comp_measurable (mX n)).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun ω => hGC _)
      (ae_of_all _ fun ω => (hG.tendsto _).comp (Ln_tendsto hF hK hFK (hXc ω) S hSm))
  have t2 : Tendsto (fun n => ∫ ω, G (Ln ν F K n (S n) fun p => Y ω p) ∂Q) atTop (𝓝 (∫ ω, G (∫ x, F x (Y ω x) ∂ν) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ((hGL n).comp_measurable (mY n)).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun ω => hGC _)
      (ae_of_all _ fun ω => (hG.tendsto _).comp (Ln_tendsto hF hK hFK (hYc ω) S hSm))
  simp only [e1] at t1
  exact tendsto_nhds_unique t1 t2

end FDD

end ConformalPhi4
