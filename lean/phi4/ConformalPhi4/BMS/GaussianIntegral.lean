import ConformalPhi4.BMS.GaussianSamples

/-! 从正权有限和过渡到区域上的平方积分。紧支协方差的一致连续性
使 Schur 行和的误差在所有平移上一致趋零。 -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.GaussianSquare
open Flow Flow.FC Classical
noncomputable section
set_option maxHeartbeats 900000

variable {U : Set E3} {P : Measure Sm} {T : Sm → Sm} {G : Sm}
local notation "μU" => (volume.restrict U : Measure E3)

private lemma quadrature [IsFiniteMeasure μU] (s : SimpleFunc E3 E3) (f : E3 → ℝ) :
    (∑ z : s.range, (μU).real (s ⁻¹' {z.val}) * f z.val) = ∫ y, f (s y) ∂μU := by
  rw [sum_coe_sort s.range (fun z => (μU).real (s ⁻¹' {z}) * f z)]
  have hi (z : E3) : Integrable ((s ⁻¹' {z}).indicator (fun _ => f z)) μU :=
    (integrable_const _).indicator (s.measurableSet_fiber z)
  simp_rw [← smul_eq_mul,← integral_indicator_const _ (s.measurableSet_fiber _)]
  rw [← integral_finsetSum _ fun z _ => hi z]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [Set.indicator,s.mem_range_self]

private lemma uniform_row [IsFiniteMeasure μU] (s : ℕ → SimpleFunc E3 E3)
    (hs : ∀ᵐ y ∂μU, Tendsto (fun n => s n y) atTop (𝓝 y))
    {g : E3 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∀ᶠ n in atTop, ∀ x : E3,
      (∫ y, |g (x - s n y)| ∂μU) ≤ (∫ y, |g y|) + 1 := by
  let V := (μU).real Set.univ
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  let e := (2*(V+1))⁻¹
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) e he
  obtain ⟨C,hC⟩ := hg.bounded_above_of_compact_support hgc
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let b := fun n y => if dist (s n y) y < δ then e else C
  have hm (n) : Measurable (b n) :=
    Measurable.ite (measurableSet_lt ((s n).measurable.dist measurable_id) measurable_const)
      measurable_const measurable_const
  have hb (n y) : ‖b n y‖ ≤ e+C := by
    unfold b
    split <;> rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] <;> linarith
  have hi (n) := (integrable_const (μ := μU) (e+C)).mono' (hm n).aestronglyMeasurable
    (ae_of_all _ (hb n))
  have ht : Tendsto (fun n => ∫ y, b n y ∂μU) atTop (𝓝 (∫ _y : E3, e ∂μU)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => e+C)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hb n)) ?_
    filter_upwards [hs] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp hy δ hδ] with n hn
    exact (if_pos hn).symm
  have he' : (∫ _y : E3, e ∂μU) < 1 := by
    rw [integral_const,smul_eq_mul]
    change V * (2*(V+1))⁻¹ < 1
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [ht.eventually (gt_mem_nhds he')] with n hn x
  have hg' := (integrable_comp_sub_left (fun u => |g u|) x (μ := volume)).mpr
    (hg.integrable_of_hasCompactSupport hgc).abs
  refine le_trans (b := ∫ y, |g (x-y)| + b n y ∂μU) ?_ ?_
  · have hm' : Measurable (fun y => |g (x-s n y)|) :=
      (hg.measurable.comp (measurable_const.sub (s n).measurable)).abs
    refine integral_mono ((integrable_const C).mono' hm'.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa using hC (x-s n y))) (hg'.integrableOn.add (hi n))
      fun y => ?_
    dsimp only [b]
    split
    next h =>
      have hu := hd (a := x - s n y) (b := x-y) (by rwa [dist_sub_left])
      rw [Real.dist_eq] at hu
      linarith only [(abs_sub_abs_le_abs_sub _ _).trans hu.le]
    next =>
      rw [← Real.norm_eq_abs]
      exact (hC _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [integral_add hg'.integrableOn (hi n)]
    exact add_le_add ((setIntegral_le_integral hg' (ae_of_all _ fun _ => abs_nonneg _)).trans_eq
      (integral_sub_left_eq_self (fun u => |g u|) volume x)) hn.le

private lemma sample_limit [IsFiniteMeasure μU] {R : ℝ}
    (hR : 0 ≤ R) (hU : ∀ᵐ y ∂μU, ‖y‖ ≤ R) (f : E3 → ℝ) (hf : Continuous f) :
    let s := (continuous_id (X := E3)).stronglyMeasurable.approxBounded R
    Tendsto (fun n => ∫ y, f (s n y) ∂μU) atTop (𝓝 (∫ y, f y ∂μU)) := by
  intro s
  have hi : StronglyMeasurable (fun y : E3 => y) := continuous_id.stronglyMeasurable
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E3) R).exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hf.measurable.comp (s n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun y => hB _ ?_) ?_
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact hi.norm_approxBounded_le hR n y
  · filter_upwards [hU] with y hy
    exact (hf.tendsto y).comp (hi.tendsto_approxBounded_of_norm_le hy)

theorem integral_bound [IsProbabilityMeasure P] [IsFiniteMeasure μU]
    (h : Stationary P T G) (hm : Measurable T) (hg : HasCompactSupport (G : E3 → ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hU : ∀ᵐ y ∂μU, ‖y‖ ≤ R)
    {a : ℝ} (ha : 0 ≤ a) (hb : a * ((∫ y, |(G : E3 → ℝ) y|) + 1) ≤ 1/4) :
    (∫⁻ ζ, ENNReal.ofReal (Real.exp (a * ∫ y in U, ((T ζ : E3 → ℝ) y)^2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (4 * (a * (volume.real U * (G : E3 → ℝ) 0)))) := by
  have hi : StronglyMeasurable (fun y : E3 => y) := continuous_id.stronglyMeasurable
  let s := hi.approxBounded R
  have hs : ∀ᵐ y ∂μU, Tendsto (fun n => s n y) atTop (𝓝 y) :=
    hU.mono fun _ hy => hi.tendsto_approxBounded_of_norm_le hy
  let f (n : ℕ) (ζ : Sm) := ENNReal.ofReal (Real.exp (a * ∫ y, ((T ζ : E3 → ℝ) (s n y))^2 ∂μU))
  have he (n : ℕ) (ζ : Sm) := quadrature (U := U) (s n) (fun y => ((T ζ : E3 → ℝ) y)^2)
  have hf (n : ℕ) : Measurable (f n) := by
    unfold f
    simp_rw [← he]
    exact (Measurable.exp ((Finset.measurable_sum _ fun i _ =>
      (((ev_meas_at i.val).comp hm).pow_const 2).const_mul _).const_mul _)).ennreal_ofReal
  have ht (ζ : Sm) : liminf (fun n => f n ζ) atTop =
      ENNReal.ofReal (Real.exp (a * ∫ y in U, ((T ζ : E3 → ℝ) y)^2)) :=
    (ENNReal.tendsto_ofReal ((sample_limit hR hU _ ((sm_cont (T ζ)).pow 2)).const_mul a).rexp).liminf_eq
  simp_rw [← ht]
  refine (lintegral_liminf_le hf).trans (le_trans (liminf_le_limsup) (limsup_le_of_le (h := ?_)))
  have hneg := hg.comp_homeomorph (Homeomorph.neg E3)
  have hc := uniform_row s hs ((sm_cont G).comp continuous_neg) hneg
  simp only [Function.comp_apply, neg_sub] at hc
  have hflip : (∫ y, |(G : E3 → ℝ) (-y)|) = ∫ y, |(G : E3 → ℝ) y| := by
    simpa only [zero_sub] using integral_sub_left_eq_self
      (fun y => |(G : E3 → ℝ) y|) volume (0:E3)
  rw [hflip] at hc
  filter_upwards [uniform_row s hs (sm_cont G) hg,hc] with n hr hc'
  let w := fun i : (s n).range => (μU).real (s n ⁻¹' {i.val})
  have hw (i) : 0 ≤ w i := ENNReal.toReal_nonneg
  have hw' : ∑ i, w i = volume.real U := by
    simpa [w,measureReal_def] using quadrature (U := U) (s n) (fun _ => 1)
  have hh := samples_bound h hm (fun i : (s n).range => i.val) hw ha hb
    (fun i => (quadrature (U := U) (s n) (fun y => |(G : E3 → ℝ) (i.val-y)|)).trans_le (hr _))
    (fun i => (quadrature (U := U) (s n) (fun y => |(G : E3 → ℝ) (y-i.val)|)).trans_le (hc' _))
  rw [hw'] at hh
  refine le_trans (lintegral_mono fun ζ => le_of_eq ?_) hh
  unfold f
  rw [← quadrature (U := U) (s n) (fun y => ((T ζ : E3 → ℝ) y)^2)]

end
end ConformalPhi4.BMS.GaussianSquare
