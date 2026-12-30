import ConformalQFT.WightmanInsert

/-! Approximation by positive normalized product tests and a Hilbert
space Cauchy criterion expressed in terms of the mixed Gram entries. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1250000
variable {n m : ℕ} {ν : Law} {S : Moments} {x : Sites n} {y : Sites m}

section General
variable {E H : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {ι : Type} {l : Filter ι} {μ : Measure E}

lemma normalized_limit {w : ι → E → ℝ} {R : ι → ℝ} (hR : Tendsto R l (𝓝 0))
    (hi : ∀ i, Integrable (w i) μ) (hm : ∀ i, (∫ a, w i a ∂μ) = 1)
    (hp : ∀ i a, 0 ≤ w i a) (hs : ∀ i a, w i a ≠ 0 → ‖a‖ ≤ R i)
    {F : E → H} (hF : ContinuousAt F 0)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun a => w i a • F a) μ) :
    Tendsto (fun i => ∫ a, w i a • F a ∂μ) l (𝓝 (F 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hF _ (half_pos hε)
  filter_upwards [hR.eventually (gt_mem_nhds hd),hmeas] with i hi' hmi
  have hg : ∀ᵐ a ∂μ, ‖w i a • F a - w i a • F 0‖ ≤ w i a * (ε/2) := by
    refine ae_of_all _ fun a => ?_
    by_cases ha : w i a = 0
    · simp [ha]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hp ..),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h (by rw [dist_zero_right]; exact (hs _ _ ha).trans_lt hi')).le
      (hp ..)
  have hi₀ := (hi i).smul_const (F 0)
  have hsub := ((hi i).mul_const (ε/2)).mono' (hmi.sub hi₀.1) hg
  have hw : Integrable (fun a => w i a • F a) μ :=
    (hsub.add hi₀).congr (ae_of_all _ fun a => sub_add_cancel _ _)
  have he : (∫ a, w i a • F 0 ∂μ) = F 0 := by rw [integral_smul_const,hm,one_smul]
  rw [dist_eq_norm,← he,← integral_sub hw hi₀]
  exact (norm_integral_le_of_norm_le ((hi i).mul_const _) hg).trans_lt
    (by rw [integral_mul_const,hm,one_mul]; exact half_lt_self hε)

end General

lemma vector_cauchy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : ℕ → H} {b : ℂ}
    (ht : Tendsto (fun ij : ℕ × ℕ => ⟪u ij.1,u ij.2⟫_ℂ) atTop (𝓝 b)) : CauchySeq u := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
  have hh : Tendsto (fun i => ⟪u i,u i⟫_ℂ) atTop (𝓝 b) := ht.comp tendsto_atTop_diagonal
  have hd : Tendsto (fun ij : ℕ × ℕ => ‖u ij.1-u ij.2‖^2) (atTop ×ˢ atTop) (𝓝 0) := by
    rw [← prod_atTop_atTop_eq] at ht
    have h := (((Complex.continuous_re.tendsto _).comp (hh.comp tendsto_fst)).sub
      (((Complex.continuous_re.tendsto _).comp ht).const_mul 2)).add
      ((Complex.continuous_re.tendsto _).comp (hh.comp tendsto_snd))
    rw [show b.re-2*b.re+b.re = 0 by ring] at h
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using hd.sqrt

lemma step_pos (k : ℕ) : 0 < stepSize k := by unfold stepSize; positivity

def pointBump (k : ℕ) : ContDiffBump (0:R3) :=
  ⟨stepSize k/4,stepSize k/2,by have := step_pos k; positivity,by linarith [step_pos k]⟩

def delta (n k : ℕ) : Tests n := fun _ =>
  ((pointBump k).hasCompactSupport_normed (μ := volume)).toSchwartzMap (pointBump k).contDiff_normed

lemma delta_local (n k : ℕ) : Localized (stepSize k) (delta n k) := by
  intro i
  refine ⟨(pointBump k).hasCompactSupport_normed,?_⟩
  change tsupport ((pointBump k).normed volume) ⊆ _
  rw [ContDiffBump.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (half_lt_self (step_pos k))

lemma delta_mass (n k : ℕ) : ∫ a, testProduct (delta n k) a = 1 :=
  prod_integral _ fun _ => (pointBump k).integral_normed

lemma delta_pos (n k : ℕ) (a : Sites n) : 0 ≤ testProduct (delta n k) a :=
  Finset.prod_nonneg fun i _ => (pointBump k).nonneg_normed (μ := volume) (a i)

lemma delta_near (n k : ℕ) (a : Sites n) (ha : testProduct (delta n k) a ≠ 0) :
    ‖a‖ ≤ stepSize k := mem_closedBall_zero_iff.mp
  (prod_support (step_pos k).le (delta_local n k) (subset_tsupport _ ha))

open private glue_conf glue_continuous from ConformalQFT.PointRPApprox

lemma gram_cont (hc : HasPointwiseCorrelations ν S) (hx : x ∈ euclideanBuffer n 0)
    (hy : y ∈ euclideanBuffer m 0) :
    ContinuousAt (fun a : Sites n × Sites m => gramAt S a.1 a.2) (x,y) := by
  have hX := euclidean_conf le_rfl hx
  have hY := euclidean_conf le_rfl hy
  have h := glue_conf hX.1 hY.1 hX.2.1 hY.2.1
  exact Complex.continuous_ofReal.continuousAt.comp
    (((hc.cont _).continuousAt (isOpen_conf.mem_nhds h)).comp glue_continuous.continuousAt)

end
end ConformalQFT.Spacetime.Wick
