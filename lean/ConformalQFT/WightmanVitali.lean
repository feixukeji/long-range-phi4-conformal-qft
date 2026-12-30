import ConformalQFT.WightmanMotion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A vector-valued convergence theorem for analytic continuation on
a plane domain. A varying norming functional reduces the Cauchy
criterion to uniqueness of scalar ultrafilter limits. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1050000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {z : ℂ} {C : ℝ} {ι : Type} {l : Filter ι}

lemma local_bound {f : ℂ → E} (hf : DifferentiableOn ℂ f U)
    (hb : ∀ w ∈ U, ‖f w‖ ≤ C) {r : ℝ} (hr : 0 < r) (hs : Metric.ball z r ⊆ U)
    {w : ℂ} (hw : w ∈ Metric.ball z r) :
    dist (f w) (f z) ≤ (C+C)/r * dist w z := by
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.mono hs) (fun y hy => ?_) hw
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (norm_sub_le ..).trans (add_le_add (hb _ (hs hy)) (hb _ (hs (Metric.mem_ball_self hr))))

lemma local_uniform [l.NeBot] {F : ι → ℂ → E} {f : ℂ → E} (ho : IsOpen U)
    (hd : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i w, w ∈ U → ‖F i w‖ ≤ C)
    (ht : ∀ w ∈ U, Tendsto (fun i => F i w) l (𝓝 (f w))) :
    TendstoLocallyUniformlyOn F f l U := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he x hx => ?_
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  let B := {y : ℂ | (C+C)/r * dist y x < ε/3}
  have hB : B ∈ 𝓝 x := (isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const))
    continuous_const).mem_nhds (by simp [show 0 < ε/3 by positivity])
  refine ⟨Metric.ball x r ∩ B,mem_nhdsWithin_of_mem_nhds (inter_mem
    (Metric.ball_mem_nhds _ hr) hB),?_⟩
  filter_upwards [(ht x hx).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/3))]
    with i hi y hy
  have h (j) := local_bound (hd j) (hb j) hr hs hy.1
  have h₁ := (le_of_tendsto ((ht y (hs hy.1)).dist (ht x hx)) (Eventually.of_forall h)).trans_lt
    (show (C+C)/r * dist y x < ε/3 from hy.2)
  have h₂ := (h i).trans_lt (show (C+C)/r * dist y x < ε/3 from hy.2)
  rw [dist_comm] at hi
  rw [dist_comm] at h₂
  exact (dist_triangle4 _ (f x) (F i x) _).trans_lt (by linarith)

lemma identity_real {f g : ℂ → E} (hU : IsPreconnected U) (hz : z ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, f (z+x) = g (z+x)) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hU hz
  have ht : Tendsto (fun x : ℝ => z+x) (𝓝[>] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := z)).add
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (show 0 < x from hx).ne'
  intro h
  obtain ⟨_,hn,hy⟩ := ((ht.eventually h).and he).exists
  exact hn hy

private lemma scalar_zero {F : ι → ℂ → ℂ} (ho : IsOpen U) (hc : IsPreconnected U) (hz : z ∈ U)
    (hd : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i w, w ∈ U → ‖F i w‖ ≤ C)
    (ht : ∀ᶠ x : ℝ in 𝓝[>] 0, Tendsto (fun i => F i (z+x)) l (𝓝 0)) (w : ℂ) (hw : w ∈ U) :
    Tendsto (fun i => F i w) l (𝓝 0) := by
  refine (Filter.tendsto_iff_ultrafilter ..).mpr fun u hu => ?_
  have hl (x : ℂ) (hx : x ∈ U) : ∃ a, Tendsto (fun i => F i x) u (𝓝 a) := by
    obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds
      (u.map (fun i => F i x)) (le_principal_iff.mpr
        (show ∀ᶠ i in u, F i x ∈ Metric.closedBall 0 C from
          Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr (hb i _ hx)))
    exact ⟨a,ha⟩
  choose! f hf using hl
  have hd' := ((local_uniform ho hd hb hf).differentiableOn
    (Eventually.of_forall hd) ho).analyticOnNhd ho
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, f (z+x) = 0 := by
    have hi : ∀ᶠ x : ℝ in 𝓝[>] 0, z+x ∈ U := by
      have h : Continuous (fun x : ℝ => z+x) := by fun_prop
      exact eventually_nhdsWithin_of_eventually_nhds
        ((h.tendsto 0).eventually (ho.mem_nhds (by simpa using hz)))
    filter_upwards [ht,hi] with x h₁ h₂
    exact tendsto_nhds_unique (hf _ h₂) (h₁.mono_left hu)
  have h := identity_real hc hz hd' (analyticOnNhd_const (v := (0:ℂ))) he hw
  rw [← show f w = 0 from h]
  exact hf _ hw

theorem vitali [CompleteSpace E] {F : ℕ → ℂ → E} (ho : IsOpen U) (hc : IsPreconnected U) (hz : z ∈ U)
    (hd : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i w, w ∈ U → ‖F i w‖ ≤ C)
    (ht : ∀ᶠ x : ℝ in 𝓝[>] 0, CauchySeq (fun i => F i (z+x))) :
    ∃ f : ℂ → E, AnalyticOnNhd ℂ f U ∧ ∀ w ∈ U, Tendsto (fun i => F i w) atTop (𝓝 (f w)) := by
  have h (w : ℂ) (hw : w ∈ U) : CauchySeq (fun i => F i w) := by
    let D (p : ℕ × ℕ) (y : ℂ) := F p.1 y - F p.2 y
    choose φ hφ hφ' using fun p => exists_dual_vector'' ℂ (D p w)
    let g (p : ℕ × ℕ) (y : ℂ) := φ p (D p y)
    have hdg (p) : DifferentiableOn ℂ (g p) U :=
      (φ p).differentiable.comp_differentiableOn ((hd p.1).sub (hd p.2))
    have hn (p y) : ‖g p y‖ ≤ ‖D p y‖ :=
      ((φ p).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ p))
    have hbg (p y) (hy : y ∈ U) : ‖g p y‖ ≤ C+C := (hn p y).trans
      ((norm_sub_le ..).trans (add_le_add (hb _ y hy) (hb _ y hy)))
    have hg : ∀ᶠ x : ℝ in 𝓝[>] 0, Tendsto (fun p => g p (z+x)) atTop (𝓝 0) := by
      filter_upwards [ht] with x hx
      rw [cauchySeq_iff_tendsto_dist_atTop_0] at hx
      simp only [dist_eq_norm] at hx
      exact squeeze_zero_norm (fun p => hn p (z+x)) hx
    have hlim := (scalar_zero ho hc hz hdg hbg hg w hw).norm
    simp only [g,hφ',RCLike.norm_ofReal,abs_norm,norm_zero] at hlim
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [dist_eq_norm,D] using hlim
  choose! f hf using fun w hw => cauchySeq_tendsto_of_complete (h w hw)
  exact ⟨f,((local_uniform ho hd hb hf).differentiableOn
    (Eventually.of_forall hd) ho).analyticOnNhd ho,hf⟩

end
end ConformalQFT.Spacetime.Wick
