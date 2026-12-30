import ConformalPhi4.BMS.GaussianIntegral

/-! A square-exponential bound for a centered, possibly nonstationary
Gaussian field. The sampled covariance has a weighted Schur bound and
its trace is controlled by the integral of the diagonal. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ProbabilityTheory ConformalPhi4 Flow Flow.FC Set Filter Topology
open scoped ENNReal

open private BMS.GaussianSquare.quadrature BMS.GaussianSquare.sample_limit
  from ConformalPhi4.BMS.GaussianIntegral
open private BMS.GaussianSquare.schur BMS.GaussianSquare.samples_inner
  BMS.GaussianSquare.samples_measurable from ConformalPhi4.BMS.GaussianSamples
open BMS.GaussianSquare (samples samples_norm)

section Samples
open scoped InnerProductSpace

variable {P : Measure Sm} {T : Sm → Sm} {G : E3 → E3 → ℝ}
    (hm : Measurable T)
    (hg : ∀ (ι : Type) [Fintype ι] (x : ι → E3) (w : ι → ℝ),
      HasGaussianLaw (fun ζ => ∑ i, w i * (T ζ : E3 → ℝ) (x i)) P)
    (hz : ∀ x, (∫ ζ, (T ζ : E3 → ℝ) x ∂P) = 0)
    (hv : ∀ x y, (∫ ζ, (T ζ : E3 → ℝ) x * (T ζ : E3 → ℝ) y ∂P) = G x y)
    {ι : Type} [Fintype ι]

include hg in
private lemma point_gaussian (x : E3) :
    HasGaussianLaw (fun ζ => (T ζ : E3 → ℝ) x) P := by
  simpa using hg Unit (fun _ => x) (fun _ => 1)

include hm hg in
private lemma sampled_gaussian (x : ι → E3) (w : ι → ℝ) :
    HasGaussianLaw (samples x w T) P := by
  refine ⟨isGaussian_of_map_eq_gaussianReal fun l => ?_⟩
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).surjective l
  rw [Measure.map_map (by fun_prop) (BMS.GaussianSquare.samples_measurable hm x w)]
  have he : (InnerProductSpace.toDual ℝ _ v) ∘ samples x w T =
      fun ζ => ∑ i, v i * √(w i) * (T ζ : E3 → ℝ) (x i) :=
    funext (BMS.GaussianSquare.samples_inner x w v)
  rw [he]
  exact ⟨_, _, (hg ι x (fun i => v i * √(w i))).map_eq_gaussianReal⟩

include hg hv in
private lemma moment_sum (x : ι → E3) (c : ι → ℝ) :
    (∫ ζ, (∑ i, c i * (T ζ : E3 → ℝ) (x i))^2 ∂P) =
      ∑ i, ∑ j, c i * c j * G (x i) (x j) := by
  have h (i) := (point_gaussian hg (x i)).memLp_two.const_mul (c i)
  have hi (i j) : Integrable (fun ζ : Sm =>
      c i * (T ζ : E3 → ℝ) (x i) * (c j * (T ζ : E3 → ℝ) (x j))) P :=
    (h i).integrable_mul (h j)
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hv, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

include hm hg hz hv in
private lemma sampled_bound [IsProbabilityMeasure P] (x : ι → E3)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {B a : ℝ} (hd : ∀ y, G y y ≤ B)
    (ha : 0 ≤ a) (hb : a * (B+1) ≤ 1/4)
    (hr : ∀ i, ∑ j, w j * |G (x i) (x j)| ≤ B+1) :
    (∫⁻ ζ, ENNReal.ofReal (Real.exp (a * ∑ i, w i * ((T ζ : E3 → ℝ) (x i))^2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (4 * (a * ((∑ i, w i) * B)))) := by
  have hsym (y z : E3) : G y z = G z y := by
    rw [← hv, ← hv]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hcol (i) : ∑ j, w j * |G (x j) (x i)| ≤ B+1 := by
    simp_rw [fun j => hsym (x j) (x i)]
    exact hr i
  have hmean (v : EuclideanSpace ℝ ι) :
      (∫ ζ, ⟪v, samples x w T ζ⟫_ℝ ∂P) = 0 := by
    simp_rw [BMS.GaussianSquare.samples_inner]
    rw [integral_finsetSum _ fun i _ =>
      (point_gaussian hg (x i)).integrable.const_mul (v i * √(w i))]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hz, mul_zero]
  have hvar (v : EuclideanSpace ℝ ι) (hunit : ‖v‖ = 1) :
      a * (∫ ζ, ⟪v, samples x w T ζ⟫_ℝ ^ 2 ∂P) ≤ 1/4 := by
    simp_rw [BMS.GaussianSquare.samples_inner]
    rw [moment_sum hg hv x (fun i => v i * √(w i))]
    exact (mul_le_mul_of_nonneg_left
      (BMS.GaussianSquare.schur hw (fun i j => G (x i) (x j)) v hunit hr hcol) ha).trans hb
  have h := BMS.GaussianSquare.finite (BMS.GaussianSquare.samples_measurable hm x w)
    (sampled_gaussian hm hg x w) hmean ha hvar
  simp_rw [samples_norm x hw] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha) (by norm_num))))
  rw [integral_finsetSum _ fun i _ =>
    (point_gaussian hg (x i)).memLp_two.integrable_sq.const_mul (w i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [integral_const_mul, sq, hv]
  exact mul_le_mul_of_nonneg_left (hd _) (hw i)

end Samples

section Approximation
variable {U : Set E3}
local notation "μU" => (MeasureTheory.volume.restrict U : Measure E3)

/-- A sequence of violating rows would have a converging subsequence.
Joint continuity on the product of the two closed balls then gives a
single integrable majorant for the corresponding sampled rows. -/
private lemma sampled_rows [IsFiniteMeasure μU] {G : E3 → E3 → ℝ}
    (hc : Continuous (Function.uncurry G)) {B R : ℝ}
    (hr : ∀ x, Integrable (G x) ∧ (∫ y, |G x y|) ≤ B)
    (s : ℕ → SimpleFunc E3 E3) (hs : ∀ n y, ‖s n y‖ ≤ R)
    (ht : ∀ᵐ y ∂μU, Tendsto (fun n => s n y) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0:E3) R,
      (∫ y, |G x (s n y)| ∂μU) ≤ B + 1 := by
  rw [eventually_atTop]
  by_contra! h
  choose k hk bad using h
  choose x hx hbad using bad
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hK := isCompact_closedBall (0:E3) R
  obtain ⟨z,_,φ,hφ,hx'⟩ := hK.tendsto_subseq hx
  obtain ⟨C,hC⟩ := (hK.prod hK).exists_bound_of_continuousOn hc.abs.continuousOn
  have hl : Tendsto (fun i => ∫ y, |G (x (φ i)) (s (k (φ i)) y)| ∂μU)
      atTop (𝓝 (∫ y, |G z y| ∂μU)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _)
      (fun i => ae_of_all _ fun y => ?_) ?_
    · intro i
      exact (hc.abs.measurable.comp
        (measurable_const.prodMk (s (k (φ i))).measurable)).aestronglyMeasurable
    · exact hC (x (φ i), s (k (φ i)) y)
        ⟨hx _, mem_closedBall_zero_iff.mpr (hs _ _)⟩
    · filter_upwards [ht] with y hy
      exact (hc.abs.tendsto (z,y)).comp
        (hx'.prodMk_nhds (hy.comp (hk'.comp hφ.tendsto_atTop)))
  have hle := (setIntegral_le_integral (s := U) (hr z).1.abs
    (ae_of_all _ fun _ => abs_nonneg _)).trans (hr z).2
  exact (lt_add_one B).not_ge ((ge_of_tendsto' hl fun i => (hbad (φ i)).le).trans hle)

end Approximation

theorem square_integral {U : Set E3} {P : Measure Sm} [IsProbabilityMeasure P]
    [IsFiniteMeasure ((MeasureTheory.volume : Measure E3).restrict U)]
    {T : Sm → Sm} (hm : Measurable T)
    (hg : ∀ (ι : Type) [Fintype ι] (x : ι → E3) (w : ι → ℝ), HasGaussianLaw (fun ζ => ∑ i, w i * (T ζ : E3 → ℝ) (x i)) P)
    (hz : ∀ x, (∫ ζ, (T ζ : E3 → ℝ) x ∂P) = 0)
    {G : E3 → E3 → ℝ} (hc : Continuous (Function.uncurry G))
    (hv : ∀ x y, (∫ ζ, (T ζ : E3 → ℝ) x * (T ζ : E3 → ℝ) y ∂P) = G x y)
    {B R : ℝ} (hr : ∀ x, Integrable (G x) ∧ (∫ y, |G x y|) ≤ B) (hd : ∀ x, G x x ≤ B)
    (hR : 0 ≤ R) (hU : ∀ᵐ y ∂(MeasureTheory.volume.restrict U), ‖y‖ ≤ R)
    {a : ℝ} (ha : 0 ≤ a) (hb : a*(B+1) ≤ 1/4) :
    (∫⁻ ζ, ENNReal.ofReal (Real.exp (a * ∫ y in U, ((T ζ : E3 → ℝ) y)^2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (4 * (a * (MeasureTheory.volume.real U * B)))) := by
  have hi : StronglyMeasurable (fun y : E3 => y) := continuous_id.stronglyMeasurable
  let s := hi.approxBounded R
  have hs : ∀ n y, ‖s n y‖ ≤ R := hi.norm_approxBounded_le hR
  have ht : ∀ᵐ y ∂(MeasureTheory.volume.restrict U), Tendsto (fun n => s n y) atTop (𝓝 y) :=
    hi.tendsto_approxBounded_ae hU
  let f (n : ℕ) (ζ : Sm) :=
    ENNReal.ofReal (Real.exp (a * ∫ y in U, ((T ζ : E3 → ℝ) (s n y))^2))
  have he (n : ℕ) (ζ : Sm) := BMS.GaussianSquare.quadrature (U := U) (s n)
    (fun y => ((T ζ : E3 → ℝ) y)^2)
  have hf (n : ℕ) : Measurable (f n) := by
    unfold f
    simp_rw [← he]
    exact (Measurable.exp ((Finset.measurable_sum _ fun i _ =>
      (((ev_meas_at i.val).comp hm).pow_const 2).const_mul _).const_mul _)).ennreal_ofReal
  have hl (ζ : Sm) : liminf (fun n => f n ζ) atTop =
      ENNReal.ofReal (Real.exp (a * ∫ y in U, ((T ζ : E3 → ℝ) y)^2)) :=
    (ENNReal.tendsto_ofReal ((BMS.GaussianSquare.sample_limit hR hU _
      ((sm_cont (T ζ)).pow 2)).const_mul a).rexp).liminf_eq
  simp_rw [← hl]
  refine (lintegral_liminf_le hf).trans (le_trans liminf_le_limsup (limsup_le_of_le (h := ?_)))
  filter_upwards [sampled_rows hc hr s hs ht] with n hn
  let w := fun i : (s n).range => (MeasureTheory.volume.restrict U).real (s n ⁻¹' {i.val})
  have hw (i) : 0 ≤ w i := ENNReal.toReal_nonneg
  have htotal : ∑ i, w i = MeasureTheory.volume.real U := by
    simpa [w, measureReal_def] using BMS.GaussianSquare.quadrature (U := U) (s n) (fun _ => 1)
  have hrow (i : (s n).range) : ∑ j, w j * |G i.val j.val| ≤ B+1 := by
    refine (BMS.GaussianSquare.quadrature (U := U) (s n) (fun y => |G i.val y|)).trans_le
      (hn i.val ?_)
    obtain ⟨y,hy⟩ := SimpleFunc.mem_range.mp i.property
    rw [← hy, mem_closedBall_zero_iff]
    exact hs n y
  have h := sampled_bound hm hg hz hv (fun i : (s n).range => i.val) hw hd ha hb hrow
  rw [htotal] at h
  refine (lintegral_mono fun ζ => le_of_eq ?_).trans h
  unfold f
  rw [← he n ζ]

end ConformalQFT.Lattice.Mesh
