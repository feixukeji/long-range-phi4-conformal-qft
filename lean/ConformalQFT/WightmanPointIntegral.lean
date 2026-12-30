import ConformalQFT.WightmanEuclideanPoint

/-! The real slice of a slab product is the integral of the Euclidean
point vectors. The mixed formula follows first by letting just the
second smoothing radius tend to zero. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1450000

section Integral
variable {X E H : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace E]
    [FirstCountableTopology E] {μ : Measure X} [IsLocallyFiniteMeasure μ]

lemma compact_param {F : E → X → H} {w : X → ℝ} {e : E} (hw : Continuous w)
    (hs : HasCompactSupport w)
    (hf : ∀ x ∈ tsupport w, ContinuousAt (Function.uncurry F) (e,x))
    (hm : ∀ᶠ t in 𝓝 e, ∀ x ∈ tsupport w, ContinuousAt (F t) x) :
    ContinuousAt (fun t => ∫ x, w x • F t x ∂μ) e := by
  have hK : IsCompact (tsupport w) := hs
  have h₀ := hm.self_of_nhds
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (F e) (tsupport w) from fun x hx => (h₀ x hx).continuousWithinAt)
  have ht : ∀ᶠ t in 𝓝 e, ∀ x ∈ tsupport w, ‖F t x‖ < C+1 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    exact (hf x hx).norm.eventually (gt_mem_nhds ((hC _ hx).trans_lt (lt_add_one C)))
  refine continuousAt_of_dominated
    (hm.mono fun _ h => (integrable_weighted hw hs h).aestronglyMeasurable)
    ?_ ((hw.integrable_of_hasCompactSupport hs).norm.mul_const (C+1)) ?_
  · filter_upwards [ht] with t h
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport w
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h _ hx).le (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hx]
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport w
    · exact continuousAt_const.smul ((hf x hx).comp (f := fun t => (t,x))
        (continuousAt_id.prodMk_nhds continuousAt_const))
    simp [image_eq_zero_of_notMem_tsupport hx]
    exact continuousAt_const

end Integral

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {r s L : ℝ} {x : Sites n} {y : Sites m} {f : Tests n}

lemma euclidean_open (n : ℕ) (r : ℝ) : IsOpen (euclideanBuffer n r) := by
  have h : Continuous (fun x : Sites n => wick ∘ x) :=
    continuous_pi fun i => continuous_wick.comp (continuous_apply i)
  simpa only [show euclideanBuffer n r =
    (fun x : Sites n => wick ∘ x) ⁻¹' buffer n r from Set.ext fun _ => wick_buffer.symm] using
    (buffer_open n r).preimage h

omit [IsProbabilityMeasure ν] in
lemma gram_iterated (hc : HasPointwiseCorrelations ν S)
    {g : Tests m} (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : Localized r f) (hg : Localized s g)
    (hx : x ∈ euclideanBuffer n r) (hy : y ∈ euclideanBuffer m s) :
    smearedGram S x y f g =
      ∫ b, testProduct g b • ∫ a, testProduct f a • gramAt S (a+x) (b+y) := by
  rw [smearedGram_eq]
  refine (integral_prod_symm _ (coupled_integrable hc hr hs hf hg hx hy)).trans ?_
  exact integral_congr_ae <| ae_of_all _ fun b => by
    dsimp only
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [coupled,mul_smul,smul_comm (testProduct g b) (testProduct f a)]

omit [IsProbabilityMeasure ν] in
lemma gram_smear_cont (hc : HasPointwiseCorrelations ν S) (hr : 0 ≤ r) (hf : Localized r f)
    (hx : x ∈ euclideanBuffer n r) (hy : y ∈ euclideanBuffer m 0) :
    ContinuousAt (fun b => ∫ a, testProduct f a • gramAt S (a+x) (b+y)) 0 := by
  have h (a : Sites n) (ha : a ∈ tsupport (testProduct f)) :=
    shifted_mem hx (prod_near hr hf ha)
  refine compact_param (F := fun b a => gramAt S (a+x) (b+y))
    (prod_continuous _) (prod_compact hr hf) (fun a ha => ?_) ?_
  · have h₁ := gram_cont hc (h _ ha) hy
    have he : (0:Sites m)+y = y := zero_add _
    rw [← he] at h₁
    exact h₁.comp (f := fun z : Sites m × Sites n => (z.2+x,z.1+y)) (x := (0,a)) (by fun_prop)
  have ht : Tendsto (fun b => b+y) (𝓝 0) (𝓝 y) := by simpa using (continuous_add_const y).tendsto 0
  filter_upwards [ht.eventually ((euclidean_open m 0).mem_nhds hy)] with b hb a ha
  exact (gram_cont hc (h _ ha) hb).comp (f := fun a => (a+x,b+y)) (by fun_prop)

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
include hi hc he hv

lemma point_cont (hx : x ∈ euclideanBuffer n 0) : ContinuousAt (point V) x := by
  have h : ContinuousAt (fun a => ⟪point V a,point V a⟫_ℂ) x := by
    refine ((gram_cont hc hx hx).comp (f := fun a => (a,a)) (by fun_prop)).congr ?_
    filter_upwards [(euclidean_open _ _).mem_nhds hx] with a ha
    exact (point_inner hi hc he hv ha ha).symm
  have h' : ContinuousAt (fun a => ⟪point V a,point V x⟫_ℂ) x := by
    refine ((gram_cont hc hx hx).comp (f := fun a => (a,x)) (by fun_prop)).congr ?_
    filter_upwards [(euclidean_open _ _).mem_nhds hx] with a ha
    exact (point_inner hi hc he hv ha hx).symm
  have ht : ContinuousAt (fun a => ‖point V a - point V x‖^2) x := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((Complex.continuous_re.continuousAt.comp h).sub
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp h'))).add continuousAt_const
  have ht' := ht.sqrt.tendsto
  simp only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Real.sqrt_zero] at ht'
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht'

lemma point_mixed (hr : 0 < r) (hl : 0 < L) (hf : Localized r f)
    (hx : x ∈ euclideanBuffer n r) (hy : y ∈ euclideanBuffer m 0) :
    ⟪insertions V r L f (wick ∘ x),point V y⟫_ℂ =
      ∫ a, testProduct f a • gramAt S (a+x) y := by
  let F (b : Sites m) := ∫ a, testProduct f a • gramAt S (a+x) (b+y)
  have hF : ContinuousAt F 0 := gram_smear_cont hc hr.le hf hx hy
  have hI : ∀ᶠ k in atTop, AEStronglyMeasurable
      (fun b => testProduct (delta m k) b • F b) volume := by
    filter_upwards [euclidean_near hy] with k hk
    refine (continuous_weighted (prod_continuous _) fun b hb => ?_).aestronglyMeasurable
    have ht := gram_smear_cont hc hr.le hf hx (shifted_mem hk
      (prod_near (step_pos k).le (delta_local _ k) hb))
    have hs : ContinuousAt (fun a => a-b) b := by fun_prop
    rw [show (0 : Sites m) = b-b from (sub_self _).symm] at ht
    have h := ht.comp (f := fun a => a-b) hs
    simpa only [Function.comp_def,← add_assoc,sub_add_cancel,F] using h
  have ht := normalized_limit (w := fun k => testProduct (delta m k))
    (step_tendsto.mono_right nhdsWithin_le_nhds) (fun k => prod_int _)
    (delta_mass m) (delta_pos m) (delta_near m) hF hI
  have hv' := (tendsto_const_nhds (x := insertions V r L f (wick ∘ x))).inner
    (𝕜 := ℂ) (point_limit hi hc he hv hy)
  rw [show (∫ a, testProduct f a • gramAt S (a+x) y) = F 0 by simp [F]]
  refine tendsto_nhds_unique_of_eventuallyEq hv' ht ?_
  filter_upwards [euclidean_near hy] with k hk
  exact (insertions_inner hi hc he hv hr hl hf hx (step_pos k) one_pos (delta_local _ k) hk).trans
    (gram_iterated hc hr.le (step_pos k).le hf (delta_local _ k) hx hk)

lemma point_integral (hr : 0 < r) (hl : 0 < L) (hf : Localized r f)
    (hx : x ∈ euclideanBuffer n r) :
    insertions V r L f (wick ∘ x) = ∫ a, testProduct f a • point V (a+x) := by
  let A := insertions V r L f (wick ∘ x)
  let p (a : Sites n) := testProduct f a • point V (a+x)
  let B := ∫ a, p a
  have hs (a : Sites n) (ha : a ∈ tsupport (testProduct f)) :=
    shifted_mem hx (prod_near hr.le hf ha)
  have hp : Integrable p := integrable_weighted (prod_continuous _) (prod_compact hr.le hf)
    (fun a ha => (point_cont hi hc he hv (hs a ha)).comp (f := fun b => b+x) (by fun_prop))
  have h₁ (y : Sites n) (hy : y ∈ euclideanBuffer n 0) :
      ⟪A,point V y⟫_ℂ = ⟪B,point V y⟫_ℂ := by
    unfold B
    rw [← inner_conj_symm (∫ a, p a) (point V y),← integral_inner hp,← integral_conj]
    unfold A
    rw [point_mixed hi hc he hv hr hl hf hx hy]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only [p]
    by_cases ha : a ∈ tsupport (testProduct f)
    · rw [inner_conj_symm,← Complex.coe_smul (testProduct f a) (point V (a+x)),
        inner_smul_left,point_inner hi hc he hv (hs a ha) hy]
      simp [Complex.real_smul]
    simp [image_eq_zero_of_notMem_tsupport ha]
  have h₂ : ⟪A,A⟫_ℂ = ⟪A,B⟫_ℂ := by
    unfold B
    rw [← integral_inner hp]
    refine (insertions_inner hi hc he hv hr hl hf hx hr hl hf hx).trans
      ((gram_iterated hc hr.le hr.le hf hf hx hx).trans ?_)
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only [p]
    by_cases ha : a ∈ tsupport (testProduct f)
    · unfold A
      rw [← Complex.coe_smul (testProduct f a) (point V (a+x)),inner_smul_right,
        point_mixed hi hc he hv hr hl hf hx (hs _ ha)]
      exact Complex.real_smul
    simp [image_eq_zero_of_notMem_tsupport ha]
  have h₃ : ⟪A,B⟫_ℂ = ⟪B,B⟫_ℂ := by
    unfold B
    rw [← integral_inner hp,← integral_inner hp]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only [p]
    by_cases ha : a ∈ tsupport (testProduct f)
    · rw [← Complex.coe_smul (testProduct f a) (point V (a+x)),
        inner_smul_right,inner_smul_right,h₁ _ (hs _ ha)]
    simp [image_eq_zero_of_notMem_tsupport ha]
  change A = B
  have h₄ : ⟪B,A⟫_ℂ = ⟪B,B⟫_ℂ := by rw [← inner_conj_symm,h₃,inner_conj_symm]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,h₂,h₄,sub_self,sub_self,sub_self]

end
end ConformalQFT.Spacetime.Wick
