import ConformalPhi4.TheoremDWhite

/-! Whole-space smooth white-noise realization of an autonomous frequency band. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff InnerProductSpace
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section

variable (D : DCutoff) (Δ : ℝ) {s : ℝ} (hs : 0 < s)
abbrev euclid := (EuclideanSpace.equiv (Fin 3) ℝ).symm

include hs in
lemma pulse_memLp (x : E3) :
    MemLp ((band s).indicator (D.pulse Δ (euclid x))) 2 volume := by
  have hm : Measurable (D.pulse Δ (euclid x)) :=
    (measurable_fst.pow_const _).mul (D.smooth.continuous.measurable.comp
      (measurable_fst.smul (measurable_const.sub measurable_snd)))
  rw [memLp_two_iff_integrable_sq (hm.indicator (measurable_band s)).aestronglyMeasurable]
  refine ((D.pulse_pair_integrable Δ hs (euclid x) (euclid x)).integrable_indicator
    (measurable_band _)).congr (Eventually.of_forall fun p => ?_)
  by_cases h : p ∈ band s <;> simp [h,pow_two]

def whole (D : DCutoff) (Δ : ℝ) {s : ℝ} (hs : 0 < s) (x : E3) : WhiteSpace :=
  (D.pulse_memLp Δ hs x).toLp _

theorem whole_inner (hs₁ : s ≤ 1) (x y : E3) :
    ⟪D.whole Δ hs x, D.whole Δ hs y⟫_ℝ = D.P Δ s 1 (euclid (x-y)) := by
  rw [map_sub,← D.band_pair Δ hs hs₁,← integral_indicator (measurable_band s),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(D.pulse_memLp Δ hs x).coeFn_toLp,(D.pulse_memLp Δ hs y).coeFn_toLp]
    with p hx hy
  unfold whole
  rw [hx,hy]
  by_cases h : p ∈ band s <;> simp [h,mul_comm]

/-- On the unit neighbourhood of x translate the spatial white noise into one large patch. -/
theorem whole_smooth : ContDiff ℝ ∞ (D.whole Δ hs) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let r := ‖x‖ + 2 + 1/(2*s)
  let a := 2*r
  let v := (WithLp.toLp 2 (fun _ : Fin 3 => r) : R3)
  let T := fun p : ℝ × R3 => p + (0,v)
  have : (volume : Measure (ℝ × R3)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have ht : MeasurePreserving T volume volume := measurePreserving_add_right _ _
  let A : WhiteSpace →ₗᵢ[ℝ] WhiteSpace := Lp.compMeasurePreservingₗᵢ ℝ T ht
  obtain ⟨g,hg⟩ := D.patch_dom Δ hs a
  have hc : ContDiff ℝ ∞ (fun y : E3 => A (hg.L [] (y + WithLp.ofLp v))) :=
    A.toContinuousLinearMap.contDiff.comp ((contDiff_infty.mpr (fun n =>
      hg.contDiff_n n [])).comp (contDiff_id.add contDiff_const))
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  apply Lp.ext
  have ht' := ht.quasiMeasurePreserving.ae (hg.L_ae [] (y + WithLp.ofLp v))
  filter_upwards [(D.pulse_memLp Δ hs y).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (hg.L [] (y + WithLp.ofLp v)) ht, ht'] with p hp hp' hp''
  change (D.whole Δ hs y) p =
    (Lp.compMeasurePreserving T ht (hg.L [] (y+WithLp.ofLp v))) p
  rw [hp', Function.comp_apply]
  change (hg.L [] (y+WithLp.ofLp v)) (T p) = _ at hp''
  unfold whole
  rw [hp,hp'',pw_nil]
  have he := D.patch_eval Δ s a (euclid y + v) (T p)
  change _ = (D.patch Δ s a (T p) : E3 → ℝ) (WithLp.ofLp (euclid y + v))
  rw [he]
  have ht0 : (T p).1 = p.1 := add_zero _
  have ht2 : (T p).2 = p.2 + v := rfl
  have hval : D.pulse Δ (euclid y + v) (T p) = D.pulse Δ (euclid y) p := by
    simp only [pulse,ht0,ht2,add_sub_add_right_eq_sub]
  by_cases h : p ∈ band s
  · rw [indicator_of_mem h]
    by_cases hn : D.pulse Δ (euclid y) p = 0
    · rw [hn]
      by_cases h' : T p ∈ strip s a 0 <;> simp only [indicator,h', if_true, if_false, hval, hn]
    have hu := D.pulse_support Δ hs h.1.1.le hn
    have hx : ‖y‖ < 1+‖x‖ := by
      rw [← dist_zero_right y,← dist_zero_right x]
      exact (dist_triangle y x 0).trans_lt (add_lt_add_left (Metric.mem_ball.mp hy) _)
    have h' : T p ∈ strip s a 0 := by
      refine ⟨ht0.symm ▸ h.1,fun i => ?_⟩
      have h0 : shift a 0 = 0 := by ext; simp [shift]
      rw [h0,add_zero,ht2]
      have hi := (PiLp.norm_apply_le (euclid y - p.2) i).trans hu
      have hj := (norm_le_pi_norm y i).trans_lt hx
      change ‖y i - p.2 i‖ ≤ _ at hi
      rw [Real.norm_eq_abs,abs_le] at hi
      rw [Real.norm_eq_abs,abs_lt] at hj
      change 0 ≤ p.2 i + r ∧ p.2 i + r < 2*r
      unfold r; constructor <;> linarith
    rw [indicator_of_mem h',hval]
  · have h' : T p ∉ strip s a 0 := fun e => h ⟨ht0 ▸ e.1,mem_univ _⟩
    rw [indicator_of_notMem h,indicator_of_notMem h']

include hs in
theorem exists_band_law (hs₁ : s ≤ 1) :
    ∃ μ : Measure Sm, IsProbabilityMeasure μ ∧
      IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) μ ∧
      (∀ x, ∫ φ, (φ : E3 → ℝ) x ∂μ = 0) ∧
      ∀ x y, ∫ φ, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂μ = D.P Δ s 1 (euclid (x-y)) := by
  have : SecondCountableTopology WhiteSpace := Lp.SecondCountableTopology
  obtain ⟨μ,hμ,hg,h₀,hk⟩ := White.exists_law (D.whole_smooth Δ hs)
  exact ⟨μ,hμ,hg,h₀,fun x y => (hk x y).trans (D.whole_inner Δ hs hs₁ x y)⟩

include hs in
theorem band_positive (hs₁ : s ≤ 1) (S : Finset E3) (r : E3 → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, r x * r y * D.P Δ s 1 (euclid (x-y)) := by
  let v := ∑ x ∈ S, r x • D.whole Δ hs x
  have hp := real_inner_self_nonneg (x := v)
  unfold v at hp
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    D.whole_inner Δ hs hs₁,← mul_assoc] at hp
  rw [Finset.sum_comm]
  refine hp.trans_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  rw [mul_comm (r x) (r y)]

end
end ConformalPhi4.Flow.FC.DCutoff
