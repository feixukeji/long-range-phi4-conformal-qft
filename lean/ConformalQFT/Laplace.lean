import ConformalPhi4.BMS.AnalyticJet
import Mathlib.Probability.Moments.ComplexMGF

/-! Convergence of real Laplace transforms gives convergence at imaginary
arguments. The probability spaces can vary and only eventual bounds at two
real endpoints are required. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace ConformalQFT
noncomputable section
set_option maxHeartbeats 1000000

private lemma on_real {g f : ℂ → ℂ} (h : ∀ x : ℝ, |x| < 2 → f x = g x) :
    ∃ᶠ z : ℂ in 𝓝[≠] 0, f z = g z := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  intro hn
  have hh : ∀ᶠ (x : ℝ) in 𝓝[≠] 0, f x = g x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-2:ℝ)<0)
      (by norm_num : (0:ℝ)<2))] with x hx using h _ (abs_lt.mpr hx)
  obtain ⟨x,hx,hne⟩ := (hh.and (ht.eventually hn)).exists
  exact hne hx

lemma vitali_disk {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 2))
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (Metric.ball 0 2))
    (hb : ∀ᶠ i in l, ∀ z ∈ Metric.ball (0:ℂ) 2, ‖F i z‖ ≤ C)
    (ht : ∀ t : ℝ, |t| < 2 → Tendsto (fun i => F i t) l (𝓝 (f t))) :
    ∀ z ∈ Metric.ball (0:ℂ) 2, Tendsto (fun i => F i z) l (𝓝 (f z)) := by
  intro z hz
  refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hu => ?_
  have h (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) 2) :
      ∃ b, Tendsto (fun i => F i w) (U : Filter ι) (𝓝 b) := by
    have hm : ∀ᶠ i in (U : Filter ι), F i w ∈ Metric.closedBall (0:ℂ) C :=
      ((hb.filter_mono hu).mono fun _ hi => mem_closedBall_zero_iff.mpr (hi w hw))
    obtain ⟨b,_,hlim⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds'
      (U.map fun i => F i w) hm
    exact ⟨b,hlim⟩
  choose! g hg using h
  have hd := ConformalPhi4.BMS.Order.bounded_limit Metric.isOpen_ball
    (hF.filter_mono hu) hg (hb.filter_mono hu)
  have he := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd Metric.isOpen_ball) (hf.analyticOnNhd Metric.isOpen_ball)
    (convex_ball (0:ℂ) (2:ℝ)).isPreconnected (z₀ := 0)
    (Metric.mem_ball_self (by norm_num)) (on_real fun t ht' =>
      tendsto_nhds_unique (hg t (by simpa [Metric.mem_ball] using ht'))
        ((ht t ht').mono_left hu))
  rw [← he hz]
  exact hg z hz

private lemma laplace_strip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (h₁ : (-2:ℝ) ∈ integrableExpSet X μ) (h₂ : (2:ℝ) ∈ integrableExpSet X μ) :
    DifferentiableOn ℂ (complexMGF X μ) (Metric.ball 0 2) ∧
    ∀ z ∈ Metric.ball (0:ℂ) 2, ‖complexMGF X μ z‖ ≤ mgf X μ (-2) + mgf X μ 2 := by
  have hind : Icc (-2:ℝ) 2 ⊆ integrableExpSet X μ :=
    convex_integrableExpSet.ordConnected.out h₁ h₂
  have hw (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) 2) : z.re ∈ Ioo (-2:ℝ) 2 :=
    abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp hz))
  refine ⟨differentiableOn_complexMGF.mono (fun z hz =>
    interior_maximal (Ioo_subset_Icc_self.trans hind) isOpen_Ioo (hw z hz)),fun z hz => ?_⟩
  have hi : Integrable (fun ω => Real.exp (z.re * X ω)) μ := hind (Ioo_subset_Icc_self (hw z hz))
  have hm : Integrable (fun ω => Real.exp (-2 * X ω)) μ := h₁
  have hp : Integrable (fun ω => Real.exp (2 * X ω)) μ := h₂
  refine norm_complexMGF_le_mgf.trans ?_
  unfold mgf
  rw [← integral_add hm hp]
  refine integral_mono hi (hm.add hp) fun ω => ?_
  rcases le_total 0 (X ω) with h|h
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hw z hz).2.le h)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (hw z hz).1.le h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem characteristic_of_laplace {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {Y : Ω' → ℝ}
    (hy : ∀ t, t ∈ integrableExpSet Y ν)
    (hi : ∀ t : ℝ, ∀ᶠ i in l, t ∈ integrableExpSet (X i) (μ i))
    (h : ∀ t : ℝ, Tendsto (fun i => mgf (X i) (μ i) t) l (𝓝 (mgf Y ν t))) :
    Tendsto (fun i => ∫ x, Complex.exp ((X i x : ℂ) * Complex.I) ∂μ i) l
      (𝓝 (∫ y, Complex.exp ((Y y : ℂ) * Complex.I) ∂ν)) := by
  have hm := (hi (-2)).and (hi 2)
  have hu := ((h (-2)).add (h 2)).eventually_le_const (lt_add_one _)
  have ht := vitali_disk (l := l) (F := fun i => complexMGF (X i) (μ i))
    (C := mgf Y ν (-2) + mgf Y ν 2 + 1) (laplace_strip (hy (-2)) (hy 2)).1
    (hm.mono fun _ h' => (laplace_strip h'.1 h'.2).1)
    ((hm.and hu).mono fun _ hh z hz =>
      ((laplace_strip hh.1.1 hh.1.2).2 z hz).trans hh.2)
    (fun t _ => by simp only [complexMGF_ofReal]; exact (Complex.continuous_ofReal.tendsto _).comp (h t))
    Complex.I (by simp [Metric.mem_ball])
  simpa only [complexMGF,mul_comm Complex.I] using ht

end
end ConformalQFT
