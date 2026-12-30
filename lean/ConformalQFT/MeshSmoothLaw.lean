import ConformalQFT.MeshSchur
import ConformalPhi4.BMS.Regulator
import ConformalPhi4.TheoremDNoise

/-! Interpolation of an infinite lattice process into the measurable space
of smooth fields. Every finite set of partial derivatives is a linear
image of finitely many lattice values. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC
open DCutoff
open scoped ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 1300000

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) {d : ℝ}

def smoothField (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d : ℝ) (σ : Spin) : Sm :=
  ⟨interpolate K d σ ∘ euclid,(interpolate_smooth hs d σ).comp euclid.contDiff⟩

lemma smoothField_measurable (d : ℝ) : Measurable (smoothField hs d) := by
  refine meas_iff.mpr fun x => ?_
  exact Measurable.tsum fun z => measurable_const.mul (measurable_pi_apply z)

def smoothLaw (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d : ℝ) (μ : State) : Measure Sm :=
  μ.map (smoothField hs d)

instance (d : ℝ) (μ : State) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (smoothLaw hs d μ) :=
  Measure.isProbabilityMeasure_map (smoothField_measurable hs d).aemeasurable

def axes (a : Fin 3 → ℕ) : Fin (wd a).length → R3 :=
  fun i => euclid (ev ((wd a).get i))

lemma axes_norm (a : Fin 3 → ℕ) (i : Fin (wd a).length) : ‖axes a i‖ = 1 := by
  change ‖EuclideanSpace.single ((wd a).get i) (1:ℝ)‖ = 1
  simp

def partialWeight (K : 𝓢(ℝ,ℝ)) (d : ℝ) (a : Fin 3 → ℕ) (x : E3) (z : Site) :=
  diff _ (axes a) (fun t => coeff K d t z) (euclid x)

def partialCov (K : 𝓢(ℝ,ℝ)) (d : ℝ) (c : Site → ℝ) (a b : Fin 3 → ℕ) (x y : E3) :=
  mixed _ _ (axes a) (axes b) (liftCov K d c) (euclid x) (euclid y)

lemma field_derivative (a : Fin 3 → ℕ) (σ : Spin) (x : E3) :
    (pa a (smoothField hs d σ) : E3 → ℝ) x =
      diff _ (axes a) (interpolate K d σ) (euclid x) := by
  have h := iter_word (smoothField hs d σ) _ (wd a).get x
  rw [List.ofFn_get,← pa_wd] at h
  rw [← h]
  let A := euclid.toContinuousLinearMap
  change iteratedFDeriv ℝ (wd a).length (interpolate K d σ ∘ A) x _ = _
  rw [A.iteratedFDeriv_comp_right (interpolate_smooth hs d σ) _
    (by exact_mod_cast (le_top : ((wd a).length:ℕ∞) ≤ ⊤))]
  rfl

lemma field_sum (a : Fin 3 → ℕ) (σ : Spin) {x : E3} {E : Finset Site}
    (hx : ∀ᶠ t in 𝓝 (euclid x), ∀ z ∉ E, coeff K d t z = 0) :
    (pa a (smoothField hs d σ) : E3 → ℝ) x = ∑ z ∈ E, partialWeight K d a x z * σ z := by
  have h : interpolate K d σ =ᶠ[𝓝 (euclid x)] fun t => ∑ z ∈ E, coeff K d t z * σ z := by
    filter_upwards [hx] with t ht
    exact tsum_eq_sum fun z hz => by rw [ht z hz,zero_mul]
  rw [field_derivative,diff_congr _ h,diff_coeff_sum]
  rfl

include hs in
lemma partialCov_continuous (d : ℝ) (c : Site → ℝ) (a b : Fin 3 → ℕ) :
    Continuous (Function.uncurry (partialCov K d c a b)) := by
  have hc (u : Fin 3 → ℕ) (z : Site) : Continuous (fun x => partialWeight K d u x z) := by
    have h := (contDiff_infty.mp (coeff_smooth K d z) (wd u).length).continuous_iteratedFDeriv le_rfl
    exact (h.eval (continuous_const (y := axes u))).comp euclid.continuous
  refine continuous_iff_continuousAt.mpr fun ⟨x,y⟩ => ?_
  obtain ⟨E,hx⟩ := coeff_local hs d (euclid x)
  obtain ⟨D,hy⟩ := coeff_local hs d (euclid y)
  let f (q : E3 × E3) := ∑ z ∈ E, ∑ w ∈ D, partialWeight K d a q.1 z *
      partialWeight K d b q.2 w * c (z-w)
  have hf : Continuous f := continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun w _ =>
    (((hc a z).comp continuous_fst).mul ((hc b w).comp continuous_snd)).mul continuous_const
  refine hf.continuousAt.congr ?_
  filter_upwards [((euclid.continuous.comp continuous_fst).tendsto (x,y)).eventually
    hx.eventually_nhds,((euclid.continuous.comp continuous_snd).tendsto (x,y)).eventually
    hy.eventually_nhds] with q hq hq'
  exact (mixed_liftCov_sum hq hq' c (axes a) (axes b)).symm

variable {μ : State} (hg : IsGaussianProcess (fun z (σ : Spin) => σ z) μ)

include hg in
lemma partial_process (d : ℝ) (a : Fin 3 → ℕ) :
    IsGaussianProcess (fun x (φ : Sm) => (pa a φ : E3 → ℝ) x) (smoothLaw hs d μ) := by
  have h : IsGaussianProcess
      (fun x (σ : Spin) => (pa a (smoothField hs d σ) : E3 → ℝ) x) μ := by
    refine hg.of_isGaussianProcess fun x => ?_
    obtain ⟨E,hx⟩ := coeff_local hs d (euclid x)
    let T : (E → ℝ) →L[ℝ] ℝ :=
      ∑ i : E, partialWeight K d a x i.val • ContinuousLinearMap.proj i
    refine ⟨E,T,fun σ => ?_⟩
    rw [field_sum hs a σ hx,← Finset.sum_coe_sort E]
    simp only [T,sum_apply,smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul]
    rfl
  refine ⟨fun I => ⟨?_⟩⟩
  have hm : Measurable (fun φ : Sm => I.restrict fun x => (pa a φ : E3 → ℝ) x) :=
    measurable_pi_lambda _ fun i => (ev_meas_at i.val).comp (pa_meas a)
  rw [smoothLaw,Measure.map_map hm (smoothField_measurable hs d)]
  exact (h.hasGaussianLaw I).isGaussian_map

include hg in
lemma partial_mean (hz : ∀ z, (∫ σ, σ z ∂μ) = 0) (d : ℝ) (a : Fin 3 → ℕ) (x : E3) :
    (∫ φ, (pa a φ : E3 → ℝ) x ∂smoothLaw hs d μ) = 0 := by
  obtain ⟨E,hx⟩ := coeff_local hs d (euclid x)
  rw [smoothLaw,integral_map (f := fun φ => (pa a φ : E3 → ℝ) x)
    (smoothField_measurable hs d).aemeasurable
    ((ev_meas_at x).comp (pa_meas a)).aestronglyMeasurable]
  simp_rw [field_sum hs a _ hx]
  rw [integral_finsetSum _ fun z _ => (hg.hasGaussianLaw_eval z).integrable.const_mul _]
  exact Finset.sum_eq_zero fun z _ => by rw [integral_const_mul,hz,mul_zero]

include hg in
lemma partial_covariance {c : Site → ℝ}
    (hv : ∀ z w, (∫ σ, σ z * σ w ∂μ) = c (z-w)) (d : ℝ) (a b : Fin 3 → ℕ) (x y : E3) :
    (∫ φ, (pa a φ : E3 → ℝ) x * (pa b φ : E3 → ℝ) y ∂smoothLaw hs d μ) =
      partialCov K d c a b x y := by
  obtain ⟨E,hx⟩ := coeff_local hs d (euclid x)
  obtain ⟨D,hy⟩ := coeff_local hs d (euclid y)
  rw [smoothLaw,integral_map (f := fun φ => (pa a φ : E3 → ℝ) x * (pa b φ : E3 → ℝ) y)
    (smoothField_measurable hs d).aemeasurable
    (((ev_meas_at x).comp (pa_meas a)).mul ((ev_meas_at y).comp (pa_meas b))).aestronglyMeasurable]
  simp_rw [field_sum hs a _ hx,field_sum hs b _ hy,Finset.sum_mul,Finset.mul_sum]
  have hi (z w : Site) : Integrable (fun σ => partialWeight K d a x z * σ z *
      (partialWeight K d b y w * σ w)) μ :=
    ((hg.hasGaussianLaw_eval z).memLp_two.const_mul _).integrable_mul
      ((hg.hasGaussianLaw_eval w).memLp_two.const_mul _)
  rw [partialCov,mixed_liftCov_sum hx hy,integral_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun w _ => hi z w]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun w _ => hi z w]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← hv,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => mul_mul_mul_comm _ _ _ _)

end
end ConformalQFT.Lattice.Mesh
