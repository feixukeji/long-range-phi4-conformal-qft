import ConformalQFT.WightmanAverage

/-! Euclidean point vectors inside the Hilbert space of bounded words.
Mixed smoothing radii tend to zero independently in the Gram matrix. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1150000

section Compact
variable {X H : Type} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : X → ℝ} {F : X → H}

lemma continuous_weighted (hw : Continuous w) (hF : ∀ x ∈ tsupport w, ContinuousAt F x) :
    Continuous (fun x => w x • F x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x ∈ tsupport w
  · exact hw.continuousAt.smul (hF _ h)
  refine (continuousAt_const (y := (0:H))).congr ?_
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
  simp only [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport w from hy),zero_smul]

lemma integrable_weighted [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (hw : Continuous w) (hs : HasCompactSupport w)
    (hF : ∀ x ∈ tsupport w, ContinuousAt F x) : Integrable (fun x => w x • F x) μ :=
  (continuous_weighted hw hF).integrable_of_hasCompactSupport
    ((show IsCompact (tsupport w) from hs).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_smul_subset_left ..))
end Compact

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {r s : ℝ} {x : Sites n} {y : Sites m}

lemma euclidean_near (hx : x ∈ euclideanBuffer n 0) :
    ∀ᶠ k in atTop, x ∈ euclideanBuffer n (stepSize k) := by
  exact (step_tendsto.mono_right nhdsWithin_le_nhds).eventually
    ((buffer_eventually (wick_buffer.mpr hx)).mono fun _ h => wick_buffer.mp h)

lemma shifted_mem (hx : x ∈ euclideanBuffer n r) {v : Sites n} (h : ∀ i, ‖v i‖ ≤ r) :
    v+x ∈ euclideanBuffer n 0 := wick_buffer.mp (wick_ordered.mpr (buffer_shifted hx h))

def coupled (f : Tests n) (g : Tests m) (a : Sites n × Sites m) :=
  testProduct f a.1 * testProduct g a.2

lemma coupled_support (f : Tests n) (g : Tests m) :
    tsupport (coupled f g) ⊆ tsupport (testProduct f) ×ˢ tsupport (testProduct g) := by
  refine closure_minimal (fun a ha => ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
  change testProduct f a.1 * testProduct g a.2 ≠ 0 at ha
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul ha),subset_tsupport _ (right_ne_zero_of_mul ha)⟩

omit [IsProbabilityMeasure ν] in
lemma coupled_integrable (hc : HasPointwiseCorrelations ν S)
    {f : Tests n} {g : Tests m} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : Localized r f) (hg : Localized s g) (hx : x ∈ euclideanBuffer n r)
    (hy : y ∈ euclideanBuffer m s) :
    Integrable (fun a : Sites n × Sites m => coupled f g a • gramAt S (a.1+x) (a.2+y)) := by
  refine integrable_weighted (((prod_continuous f).comp continuous_fst).mul
    ((prod_continuous g).comp continuous_snd)) ?_ ?_
  · exact (IsCompact.prod (prod_compact hr hf) (prod_compact hs hg)).of_isClosed_subset
      (isClosed_tsupport _) (coupled_support f g)
  intro a ha
  have h := coupled_support f g ha
  exact (gram_cont hc (shifted_mem hx (prod_near hr hf h.1))
    (shifted_mem hy (prod_near hs hg h.2))).comp
      (f := fun b : Sites n × Sites m => b+(x,y)) (continuous_id.add continuous_const).continuousAt

lemma smearedGram_eq (S : Moments) (x : Sites n) (y : Sites m) (f : Tests n) (g : Tests m) :
    smearedGram S x y f g =
      ∫ a : Sites n × Sites m, coupled f g a • gramAt S (a.1+x) (a.2+y) := by
  simp only [smearedGram,coupled,Complex.real_smul,Complex.ofReal_mul]

omit [IsProbabilityMeasure ν] in
lemma gram_delta_limit (hc : HasPointwiseCorrelations ν S)
    (hx : x ∈ euclideanBuffer n 0) (hy : y ∈ euclideanBuffer m 0) :
    Tendsto (fun k : ℕ × ℕ => smearedGram S x y (delta n k.1) (delta m k.2))
      atTop (𝓝 (gramAt S x y)) := by
  rw [← prod_atTop_atTop_eq]
  let w (k : ℕ × ℕ) := coupled (delta n k.1) (delta m k.2)
  let R (k : ℕ × ℕ) := max (stepSize k.1) (stepSize k.2)
  let G (a : Sites n × Sites m) := gramAt S (a.1+x) (a.2+y)
  have ht := step_tendsto.mono_right nhdsWithin_le_nhds
  have hR : Tendsto R (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [max_self] using! (ht.comp tendsto_fst).max (ht.comp tendsto_snd)
  have hw (k : ℕ × ℕ) : Integrable (w k) := (prod_int _).mul_prod (prod_int _)
  have hm (k : ℕ × ℕ) : (∫ a, w k a) = 1 := by
    change (∫ a : Sites n × Sites m, testProduct (delta n k.1) a.1 * testProduct (delta m k.2) a.2
      ∂volume.prod volume) = 1
    rw [integral_prod_mul,delta_mass,delta_mass,one_mul]
  have hG : ContinuousAt G 0 := by
    have h := gram_cont hc hx hy
    rw [← zero_add (x,y)] at h
    exact h.comp (f := fun a => a+(x,y)) (x := 0) (by fun_prop)
  simp_rw [smearedGram_eq]
  rw [show gramAt S x y = G 0 by simp [G]]
  refine normalized_limit (w := w) hR hw hm
    (fun _ _ => mul_nonneg (delta_pos ..) (delta_pos ..)) ?_ hG ?_
  · intro k a ha
    exact max_le_max (delta_near _ _ _ (left_ne_zero_of_mul ha))
      (delta_near _ _ _ (right_ne_zero_of_mul ha))
  filter_upwards [tendsto_fst.eventually (euclidean_near hx),
    tendsto_snd.eventually (euclidean_near hy)] with k hk hl
  exact (coupled_integrable hc (step_pos _).le (step_pos _).le (delta_local _ _) (delta_local _ _)
    hk hl).aestronglyMeasurable

def approxPoint (V : Word → H) (k : ℕ) (z : Points n) :=
  insertions V (stepSize k) 1 (delta n k) z

def point (V : Word → H) (x : Sites n) := limUnder atTop (fun k => approxPoint V k (wick ∘ x))

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
include hi hc he hv

lemma approximant_inner (hx : x ∈ euclideanBuffer n 0) (hy : y ∈ euclideanBuffer m 0) :
    Tendsto (fun k : ℕ × ℕ =>
      ⟪approxPoint V k.1 (wick ∘ x),approxPoint V k.2 (wick ∘ y)⟫_ℂ)
      atTop (𝓝 (gramAt S x y)) := by
  refine (gram_delta_limit hc hx hy).congr' ?_
  rw [← prod_atTop_atTop_eq]
  filter_upwards [tendsto_fst.eventually (euclidean_near hx),
    tendsto_snd.eventually (euclidean_near hy)] with k hk hl
  exact (insertions_inner hi hc he hv (step_pos _) one_pos (delta_local _ _) hk
    (step_pos _) one_pos (delta_local _ _) hl).symm

lemma point_limit (hx : x ∈ euclideanBuffer n 0) :
    Tendsto (fun k => approxPoint V k (wick ∘ x)) atTop (𝓝 (point V x)) := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete
    (vector_cauchy (u := fun k => approxPoint V k (wick ∘ x)) (approximant_inner hi hc he hv hx hx))
  unfold point
  rw [hp.limUnder_eq]
  exact hp

lemma point_inner (hx : x ∈ euclideanBuffer n 0) (hy : y ∈ euclideanBuffer m 0) :
    ⟪point V x,point V y⟫_ℂ = gramAt S x y := by
  have hh := (approximant_inner hi hc he hv hx hy).comp
    (show Tendsto (fun k : ℕ => (k,k)) atTop atTop from tendsto_atTop_diagonal)
  exact tendsto_nhds_unique ((point_limit hi hc he hv hx).inner (𝕜 := ℂ)
    (point_limit hi hc he hv hy)) hh

end
end ConformalQFT.Spacetime.Wick
