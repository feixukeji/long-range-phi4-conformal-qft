import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-! Convergence of averages with both the integrand and the law varying.
Joint convergence gives uniform approximation on each compact set.
The second moment pays for removing a bounded continuous truncation.
No countability of the index filter is assumed. -/
namespace ConformalQFT.Lattice.WeakAverage
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 1400000

variable {ι X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {P : ι → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    {𝕜 : Type} [RCLike 𝕜] {F : ι → X → 𝕜} {f : X → 𝕜}

def Varies (l : Filter ι) (F : ι → X → 𝕜) (f : X → 𝕜) :=
  ∀ x, Tendsto (fun p : ι × X => F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))

omit [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma uniform {S : Set X} (hS : IsCompact S) (hf : Continuous f) (h : Varies l F f)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in l, ∀ x ∈ S, ‖F i x - f x‖ < δ := by
  have ht : {p : ι × X | ‖F p.1 p.2 - f p.2‖ < δ} ∈ l ×ˢ 𝓝ˢ S := by
    refine hS.mem_prod_nhdsSet_of_forall fun x _ => ?_
    have hl := ((h x).sub ((hf.tendsto x).comp (tendsto_snd (f := l)))).norm
    rw [sub_self,norm_zero] at hl
    exact hl.eventually_lt_const hδ
  obtain ⟨s,hs,t,ht',hst⟩ := mem_prod_iff.mp ht
  exact eventually_of_mem hs fun i hi x hx => hst (a := (i,x)) ⟨hi,subset_of_mem_nhdsSet ht' hx⟩

theorem bounded (ht : IsTightMeasureSet (range fun i => (P i : Measure X)))
    (hw : Tendsto P l (𝓝 Q)) (hf : Continuous f) (hv : Varies l F f)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x, ‖f x‖ ≤ B)
    (hm : ∀ᶠ i in l, Measurable (F i) ∧ ∀ x, ‖F i x‖ ≤ B) :
    Tendsto (fun i => ∫ x, F i x ∂(P i : Measure X)) l (𝓝 (∫ x, f x ∂(Q : Measure X))) := by
  let g : X →ᵇ 𝕜 := BoundedContinuousFunction.ofNormedAddCommGroup f hf B hb
  have hs := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp hw g
  refine hs.congr_dist (Metric.tendsto_nhds.mpr fun δ hd => ?_)
  let η := δ/(8*B)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨S,hS,hsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    _ (ENNReal.ofReal_pos.mpr he)
  have hmS := hS.measurableSet.compl
  filter_upwards [uniform hS hf hv (show 0 < δ/4 by positivity),hm] with i hi hfi
  let μ := (P i : Measure X)
  have hμ : μ.real Sᶜ ≤ η := ENNReal.toReal_le_of_le_ofReal he.le (hsmall μ ⟨i,rfl⟩)
  have hF := Integrable.of_bound (μ := μ) hfi.1.aestronglyMeasurable B (ae_of_all _ hfi.2)
  have h₁ := (integrable_const (μ := μ) (2*B)).indicator hmS
  have h₂ := integrable_const (μ := μ) (δ/4)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm,
    ← integral_sub hF (g.integrable μ)]
  refine (norm_integral_le_of_norm_le (h₂.add h₁) (ae_of_all _ fun x => ?_)).trans_lt ?_
  · change ‖F i x - f x‖ ≤ δ/4 + Sᶜ.indicator (fun _ => 2*B) x
    by_cases hx : x ∈ S
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx),add_zero]
      exact (hi x hx).le
    rw [indicator_of_mem (mem_compl hx)]
    exact (norm_sub_le ..).trans (by linarith [hfi.2 x,hb x])
  · simp only [Pi.add_apply]
    rw [integral_add h₂ h₁,integral_const,probReal_univ,one_smul,integral_indicator hmS,
      setIntegral_const,smul_eq_mul]
    have hp := (le_div_iff₀ (by positivity : 0 < 8*B)).mp hμ
    linarith

variable [l.NeBot] {C : ℝ}

theorem square (ht : IsTightMeasureSet (range fun i => (P i : Measure X)))
    (hw : Tendsto P l (𝓝 Q)) (hf : Continuous f) (hv : Varies l F f)
    (hm : ∀ᶠ i in l, Measurable (F i) ∧
      Integrable (fun x => ‖F i x‖^2) (P i : Measure X) ∧
      (∫ x, ‖F i x‖^2 ∂(P i : Measure X)) ≤ C) :
    Integrable (fun x => ‖f x‖^2) (Q : Measure X) ∧ (∫ x, ‖f x‖^2 ∂(Q : Measure X)) ≤ C := by
  let cut (n : ℕ) (z : 𝕜) := min (‖z‖^2) (n:ℝ)
  have cont (n) : Continuous (cut n) := by unfold cut; fun_prop
  have hpos (n z) : 0 ≤ cut n z := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hsize (n z) : ‖cut n z‖ ≤ (n:ℝ)+1 := by
    rw [Real.norm_of_nonneg (hpos n z)]
    exact (min_le_right ..).trans (le_add_of_nonneg_right zero_le_one)
  have hi (n) (μ : ProbabilityMeasure X) {g : X → 𝕜} (hg : Measurable g) :
      Integrable (fun x => cut n (g x)) (μ : Measure X) :=
    Integrable.of_bound ((cont n).measurable.comp hg).aestronglyMeasurable _
      (ae_of_all _ fun _ => hsize n _)
  have hb (n) : (∫ x, cut n (f x) ∂(Q : Measure X)) ≤ C := by
    refine le_of_tendsto (bounded (F := fun i x => cut n (F i x)) ht hw ((cont n).comp hf)
      (fun x => ((cont n).tendsto _).comp (hv x)) (by positivity : 0 < (n:ℝ)+1)
      (fun _ => hsize n _) (hm.mono fun i h => ⟨(cont n).measurable.comp h.1,fun _ => hsize n _⟩)) ?_
    filter_upwards [hm] with i h
    exact (integral_mono (hi n (P i) h.1) h.2.1 (fun _ => min_le_left _ _)).trans h.2.2
  have he (x : X) : ENNReal.ofReal (‖f x‖^2) = ⨆ n, ENNReal.ofReal (cut n (f x)) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (‖f x‖^2)
    exact le_antisymm (le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le)))
      (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hle : (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂(Q : Measure X)) ≤ ENNReal.ofReal C := by
    simp_rw [he]
    rw [lintegral_iSup (fun n => (show Measurable (fun x => cut n (f x))
      from ((cont n).comp hf).measurable).ennreal_ofReal)
      (fun _ _ h x => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n Q hf.measurable)
      (ae_of_all _ fun x => hpos n (f x))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hp : 0 ≤ᵐ[(Q : Measure X)] (fun x => ‖f x‖^2) := ae_of_all _ fun x => sq_nonneg _
  have hfin : Integrable (fun x => ‖f x‖^2) (Q : Measure X) :=
    ⟨(hf.norm.pow 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC := (integral_nonneg (μ := (Q : Measure X)) (fun x => hpos 0 (f x))).trans (hb 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hfin hp] at hle
  exact ⟨hfin,(ENNReal.ofReal_le_ofReal_iff hC).mp hle⟩

private def clip (r : ℝ) (z : 𝕜) : 𝕜 := (r / (r + ‖z‖)) • z

private lemma clipped {r : ℝ} (hr : 0 < r) :
    Continuous (clip (𝕜 := 𝕜) r) ∧ ∀ z : 𝕜, ‖clip r z‖ ≤ r ∧ ‖z - clip r z‖ ≤ ‖z‖^2/r := by
  constructor
  · unfold clip
    fun_prop (disch := intro z; positivity)
  intro z
  have hp : 0 < r+‖z‖ := by positivity
  constructor
  · rw [clip,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith [sq_nonneg r]
  · rw [clip]
    nth_rw 1 [← one_smul ℝ z]
    rw [← sub_smul,norm_smul,
      show 1-r/(r+‖z‖) = ‖z‖/(r+‖z‖) by field_simp; ring,
      Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hr (le_add_of_nonneg_right (norm_nonneg _))

omit [l.NeBot] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] in
private lemma clip_integral {μ : Measure X} [IsProbabilityMeasure μ] {g : X → 𝕜} {r : ℝ}
    (hr : 0 < r) (hg : Measurable g) (hi : Integrable (fun x => ‖g x‖^2) μ)
    (hb : (∫ x, ‖g x‖^2 ∂μ) ≤ C) :
    dist (∫ x, g x ∂μ) (∫ x, clip r (g x) ∂μ) ≤ C/r := by
  obtain ⟨hcont,hclip⟩ := clipped (𝕜 := 𝕜) hr
  have hgi : Integrable g μ :=
    ((integrable_const (1:ℝ)).add hi).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by
      change ‖g x‖ ≤ 1 + ‖g x‖^2
      nlinarith [sq_nonneg (‖g x‖-1)])
  have hj : Integrable (fun x => clip r (g x)) μ :=
    Integrable.of_bound (hcont.measurable.comp hg).aestronglyMeasurable r
      (ae_of_all _ fun _ => (hclip _).1)
  rw [dist_eq_norm,← integral_sub hgi hj]
  refine (norm_integral_le_of_norm_le (hi.div_const r)
    (ae_of_all _ fun _ => (hclip _).2)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hb hr.le

theorem integral (ht : IsTightMeasureSet (range fun i => (P i : Measure X)))
    (hw : Tendsto P l (𝓝 Q)) (hf : Continuous f) (hv : Varies l F f)
    (hm : ∀ᶠ i in l, Measurable (F i) ∧
      Integrable (fun x => ‖F i x‖^2) (P i : Measure X) ∧
      (∫ x, ‖F i x‖^2 ∂(P i : Measure X)) ≤ C) :
    Tendsto (fun i => ∫ x, F i x ∂(P i : Measure X)) l (𝓝 (∫ x, f x ∂(Q : Measure X))) := by
  obtain ⟨hi,hb⟩ := square ht hw hf hv hm
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hδ : 0 < δ/3 := by positivity
  obtain ⟨r,hr'⟩ := exists_gt (max 0 (C/(δ/3)))
  obtain ⟨hr,h₁⟩ := max_lt_iff.mp hr'
  have hR : C/r < δ/3 := (div_lt_iff₀' hr).mpr ((div_lt_iff₀ hδ).mp h₁)
  obtain ⟨hc,hclip⟩ := clipped (𝕜 := 𝕜) hr
  have h := bounded (F := fun i x => clip r (F i x)) ht hw (hc.comp hf)
    (fun x => (hc.tendsto _).comp (hv x)) hr (fun _ => (hclip _).1)
    (hm.mono fun i h => ⟨hc.measurable.comp h.1,fun _ => (hclip _).1⟩)
  have hlast := clip_integral hr hf.measurable hi hb
  filter_upwards [hm,Metric.tendsto_nhds.mp h _ hδ] with i hmi ht'
  have hfirst := clip_integral hr hmi.1 hmi.2.1 hmi.2.2
  refine (dist_triangle4 _ (∫ x, clip r (F i x) ∂(P i : Measure X))
    (∫ x, clip r (f x) ∂(Q : Measure X)) _).trans_lt ?_
  rw [dist_comm (∫ x, clip r (f x) ∂(Q : Measure X))]
  simp only [Function.comp_apply] at ht'
  linarith only [hfirst,hlast,ht',hR]

end
end ConformalQFT.Lattice.WeakAverage
