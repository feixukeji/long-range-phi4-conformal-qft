import ConformalQFT.WightmanPositions

/-! Analytic insertions with arbitrary centers. Their Euclidean Gram
matrices depend only on the tests and centers. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1150000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {r L s K R : ℝ} {f : Tests n} {g : Tests m} {x : Sites n} {y : Sites m}

def insertions (V : Word → H) (r L : ℝ) (f : Tests n) (z : Points n) :=
  unclipped V r L f (freeGaps r z)

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)

include hi hc he hv
lemma insertions_analytic (hr : 0 < r) (hl : 0 < L) (hf : Localized r f) :
    AnalyticOnNhd ℂ (insertions V r L f) (buffer n r) := by
  obtain ⟨J,hj,h⟩ := exp_exists ν L f
  intro z hz
  exact (unclipped_analytic hi hc he hv hl hj h hr hf _ (freeGaps_mem hz)).comp
    (gaps_analytic r z)

lemma insertions_bound (hr : 0 < r) (hl : 0 < L) (hf : Localized r f)
    {J : ℝ} (hj : 0 < J) (h : Exponential ν L J f) {z : Points n} (hR : 1 ≤ R)
    (hz : freeGaps r z ∈ region n R) :
    ‖insertions V r L f z‖ ≤ productBound n J L R :=
  unclipped_bound hi hc he hv hl hj h hr hf hR hz

lemma insertions_inner (hr : 0 < r) (hl : 0 < L) (hf : Localized r f) (hx : x ∈ euclideanBuffer n r)
    (hs : 0 < s) (hk : 0 < K) (hg : Localized s g) (hy : y ∈ euclideanBuffer m s) :
    ⟪insertions V r L f (wick ∘ x),insertions V s K g (wick ∘ y)⟫_ℂ =
      smearedGram S x y f g := by
  rw [insertions,insertions,freeGaps_wick,freeGaps_wick,unclipped_gram hi hc he hv hr hl hf
    hs hk hg (freeTimes_positive hx) (freeTimes_positive hy),locations_inverse,locations_inverse]

lemma insertions_empty (hr : 0 < r) (hl : 0 < L) (f : Tests 0) (z : Points 0) :
    insertions V r L f z = V emptyWord := by
  obtain ⟨J,hj,h⟩ := exp_exists ν L f
  have hh := truncation_limit hi hc he hv hl hj h hr (fun i => Fin.elim0 i)
    (z := freeGaps r z) (fun i => Fin.elim0 i)
  exact tendsto_nhds_unique hh (by simp [truncated,chain])
omit hi hc he hv

lemma buffer_shifted (hx : x ∈ euclideanBuffer n r)
    {v : Sites n} (h : ∀ i, ‖v i‖ ≤ r) : positiveTimes (v+x) ∧ ordered (v+x) := by
  have hb (i) : |v i 0| ≤ r := (PiLp.norm_apply_le (v i) 0).trans (h i)
  constructor
  · intro i
    rw [Pi.add_apply,PiLp.add_apply]
    linarith [(abs_le.mp (hb i)).1,hx.1 i]
  intro i j hij
  simp only [Pi.add_apply,PiLp.add_apply]
  linarith [(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1,hx.2 i j hij]

lemma prod_continuous (f : Tests n) : Continuous (testProduct f) :=
  continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)

lemma prod_int (f : Tests n) : Integrable (testProduct f) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i : Fin n => ⇑(f i)) fun i => (f i).integrable

lemma prod_integral (f : Tests n) (hf : ∀ i, (∫ v, f i v) = 1) :
    ∫ v, testProduct f v = 1 := by
  unfold testProduct
  rw [integral_fintype_prod_volume_eq_prod (fun i => ⇑(f i))]
  exact Finset.prod_eq_one fun i _ => hf i

lemma prod_support (hr : 0 ≤ r) (hf : Localized r f) :
    tsupport (testProduct f) ⊆ Metric.closedBall 0 r := by
  refine closure_minimal (fun a ha => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (mem_ball_zero_iff.mp
    ((hf i).2 (subset_tsupport _ (Finset.prod_ne_zero_iff.mp
      (show ∏ j, f j (a j) ≠ 0 from ha) i (Finset.mem_univ _))))).le

lemma prod_compact (hr : 0 ≤ r) (hf : Localized r f) :
    HasCompactSupport (testProduct f) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (prod_support hr hf)

lemma prod_near (hr : 0 ≤ r) (hf : Localized r f) {a : Sites n} (h : a ∈ tsupport (testProduct f)) :
    ∀ i, ‖a i‖ ≤ r := fun i => (norm_le_pi_norm a i).trans
      (mem_closedBall_zero_iff.mp (prod_support hr hf h))

end
end ConformalQFT.Spacetime.Wick
