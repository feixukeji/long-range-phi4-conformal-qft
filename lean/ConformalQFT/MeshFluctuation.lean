import ConformalQFT.MeshJets
import ConformalQFT.MeshProcess
import ConformalQFT.MeshInterLimit

/-! Infinite-volume fluctuations at each mesh depth as laws on smooth
fields. Their coordinate jets have the interpolated covariance. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS
open DCutoff
open scoped ContDiff SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1400000

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {s L : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 ≤ L)

include hn he hl in
lemma step_exists (k : ℕ) :
    ∃ μ : State, IsProbabilityMeasure μ ∧ IsGaussianProcess (fun i (σ : Spin) => σ i) μ ∧
      (∀ z, (∫ σ, σ z ∂μ) = 0) ∧ ∀ z w, (∫ σ, σ z * σ w ∂μ) =
        Shell.fluctuation F s ((3-2*s)/2) L k (z-w) :=
  lattice_gaussian (Shell.block_even _ _ _ _ _ _)
    (Shell.fluctuation_positive ⟨he.1,by linarith [he.2]⟩ F.continuous.measurable hn _ hl k)

def noise (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 ≤ L) (k : ℕ) : Measure Sm :=
  smoothLaw hs (spacing L k) (step_exists hn he hl k).choose

instance (k : ℕ) : IsProbabilityMeasure (noise hs hn he hl k) := by
  have := (step_exists hn he hl k).choose_spec.1
  unfold noise
  infer_instance

lemma noise_gaussian (k : ℕ) (a : MultiIndex) :
    IsGaussianProcess (fun x (φ : Sm) => (pa a φ : E3 → ℝ) x) (noise hs hn he hl k) :=
  partial_process hs (step_exists hn he hl k).choose_spec.2.1 _ _

lemma noise_mean (k : ℕ) (a : MultiIndex) (x : E3) :
    (∫ φ, (pa a φ : E3 → ℝ) x ∂noise hs hn he hl k) = 0 :=
  partial_mean hs (step_exists hn he hl k).choose_spec.2.1
    (step_exists hn he hl k).choose_spec.2.2.1 _ _ _

lemma noise_cov (k : ℕ) (a b : MultiIndex) (x y : E3) :
    (∫ φ, (pa a φ : E3 → ℝ) x * (pa b φ : E3 → ℝ) y ∂noise hs hn he hl k) =
      partialCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k) a b x y :=
  partial_covariance hs (step_exists hn he hl k).choose_spec.2.1
    (step_exists hn he hl k).choose_spec.2.2.2 _ _ _ _ _

lemma noise_values (k : ℕ) (x y : E3) :
    (∫ φ, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂noise hs hn he hl k) =
      liftCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k)
        (euclid x) (euclid y) := by
  have hz (f : R3 → ℝ) (t : R3) : diff _ (axes 0) f t = f t := rfl
  simpa only [pa_zero,partialCov,mixed,hz] using noise_cov hs hn he hl k 0 0 x y

lemma noise_cardinal (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (k : ℕ) (z w : Site) :
    let x := fun y => (spacing L k • embed y).ofLp
    (∫ φ, (φ : E3 → ℝ) (x z) * (φ : E3 → ℝ) (x w) ∂noise hs hn he hl k) =
      Shell.fluctuation F s ((3-2*s)/2) L k (z-w) := by
  intro x
  have hp := zero_lt_one.trans_le hl
  rw [noise_values]
  exact liftCov_cardinal hc (show 0 < spacing L k by unfold spacing; positivity) _ z w

lemma noise_gaussian_values (k : ℕ) :
    IsGaussianProcess (fun x (φ : Sm) => (φ : E3 → ℝ) x) (noise hs hn he hl k) := by
  simpa only [pa_zero] using noise_gaussian hs hn he hl k 0

lemma noise_character (k : ℕ) {ι : Type} [Fintype ι] (x : ι → E3) (a : ι → ℝ) :
    (∫ φ, Complex.exp (↑(∑ i, a i * (φ : E3 → ℝ) (x i)) * Complex.I) ∂noise hs hn he hl k) =
      Complex.exp (-(↑(∑ i, ∑ j, a i * a j *
        liftCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k)
          (euclid (x i)) (euclid (x j))) : ℂ) / 2) := by
  let P := noise hs hn he hl k
  let Y (φ : Sm) := ∑ i, a i * (φ : E3 → ℝ) (x i)
  have hg := noise_gaussian_values hs hn he hl k
  have hy : HasGaussianLaw Y P := ((hg.comp_right x).smul a).hasGaussianLaw_fun_sum
  have hz : (∫ φ, Y φ ∂P) = 0 := by
    unfold Y
    rw [integral_finsetSum _ fun i _ =>
      (hg.hasGaussianLaw_eval (x i)).integrable.const_mul (a i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have h := noise_mean hs hn he hl k 0 (x i)
    simp only [pa_zero] at h
    rw [h,mul_zero]
  have hi (i j) : Integrable (fun φ : Sm =>
      a i * (φ : E3 → ℝ) (x i) * (a j * (φ : E3 → ℝ) (x j))) P :=
    ((hg.hasGaussianLaw_eval (x i)).memLp_two.const_mul _).integrable_mul
      ((hg.hasGaussianLaw_eval (x j)).memLp_two.const_mul _)
  have hv : Var[Y;P] = ∑ i, ∑ j, a i * a j *
      liftCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k)
        (euclid (x i)) (euclid (x j)) := by
    rw [variance_eq_integral hy.aemeasurable,hz]
    simp only [Y,sub_zero,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← noise_values hs hn he hl k,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)
  have ht := charFun_gaussianReal (μ := (∫ φ, Y φ ∂P)) (v := (Var[Y;P]).toNNReal) 1
  rw [← hy.map_eq_gaussianReal] at ht
  rw [charFun_apply,integral_map hy.aemeasurable (by fun_prop),hz,
    Real.coe_toNNReal _ (variance_nonneg _ _),hv] at ht
  simpa [Y,Real.inner_apply,neg_div] using ht

include hr in
theorem noise_character_limit (hL : 1 < L) {ι : Type} [Fintype ι] (x : ι → E3) (a : ι → ℝ) :
    Tendsto (fun k => ∫ φ, Complex.exp (↑(∑ i, a i * (φ : E3 → ℝ) (x i)) * Complex.I)
      ∂noise hs hn he hL.le k) atTop (𝓝 (Complex.exp (-(↑(∑ i, ∑ j, a i * a j *
        Shell.limitKernel F s (Ioc 1 L) (euclid (x i) - euclid (x j))) : ℂ) / 2))) := by
  simp_rw [noise_character]
  refine (Tendsto.neg (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)).div_const _
    |>.cexp
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (interpolate_limit hs hr F he hL tendsto_const_nhds tendsto_const_nhds).const_mul _

end
end ConformalQFT.Lattice.Mesh
