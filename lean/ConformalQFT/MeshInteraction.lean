import ConformalQFT.MeshGaussian
import ConformalQFT.MeshTranslation
import ConformalQFT.SpinCompact
import ConformalQFT.SpinSpecification

/-! The finite twisted interacting law in both density and fluctuation
variables. Local Laplace limits at the origin control exponential moments
at every site by signed translation invariance. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 ProbabilityTheory SpinCompact
open scoped Real FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000

def tilt (s g m : ℝ) (N : ℕ) (x : Coordinates N) :=
  -∑ i, potential s g m (x i)

def initialLaw (s : ℝ) (N : ℕ) :=
  (multivariateGaussian 0 (operator N s)⁻¹).map (MeasurableEquiv.toLp 2 (Coordinates N)).symm

instance (s : ℝ) (N : ℕ) : IsProbabilityMeasure (initialLaw s N) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Coordinates N)).symm.measurable.aemeasurable

variable {N : ℕ} {g s m : ℝ}

theorem twisted_density (hN : Odd N) (s g m : ℝ) :
    twistedLaw s g m N = (initialLaw s N).tilted (tilt s g m N) := by
  rw [initialLaw,← normal_density (operator_positive hN s),
    tilted_tilted (normal_integrable (operator_positive hN s)),twistedLaw]
  exact congrArg (Measure.tilted MeasureTheory.volume)
    (funext fun x => sub_eq_add_neg _ _)

theorem twisted_assembly {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) {l q J : ℕ}
    (hl : Odd l) (hq : Odd q) (hJ : J ≠ 0) (g m : ℝ) :
    let M := q*l^J
    let μ := scaleLaw M (lastCov F s q (l^J)) ((l:ℝ)^J) ((3-2*s)/2)
    twistedLaw s g m M = ((assemble F s l M J μ).map
      (MeasurableEquiv.toLp 2 (Coordinates M)).symm).tilted (tilt s g m M) := by
  dsimp only
  rw [assemble_law hB hF hn hs hl hq hJ]
  exact twisted_density (hq.mul hl.pow) _ _ _

lemma tilt_continuous (s g m : ℝ) (N : ℕ) : Continuous (tilt s g m N) := by
  unfold tilt potential wick4 wick2
  fun_prop

lemma tilt_bound (s : ℝ) (hg : 0 < g) (m : ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ x : Coordinates N, tilt s g m N x + (∑ i, x i ^ 2) ≤ C := by
  let v := variance s
  let A := 1 + 6*g*v - m
  let R := A^2/(4*g) + m*v - 3*g*v^2
  have he (r : ℝ) : -potential s g m r + r^2 ≤ R := by
    have hh : -potential s g m r + r^2 = R - (2*g*r^2-A)^2/(4*g) := by
      unfold R A v potential wick4 wick2
      field_simp
      ring
    rw [hh]
    exact sub_le_self _ (by positivity)
  refine ⟨∑ _i : Box N, R,fun x => ?_⟩
  rw [tilt,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => he _

lemma tilt_integrable (s : ℝ) (hg : 0 < g) (m : ℝ) (N : ℕ) :
    Integrable (fun x => Real.exp (tilt s g m N x)) (initialLaw s N) := by
  obtain ⟨C,hC⟩ := tilt_bound s hg m N
  refine Integrable.of_bound (tilt_continuous s g m N).rexp.aestronglyMeasurable
    (Real.exp C) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (hC x))

lemma twisted_probability (hN : Odd N) (s : ℝ) (hg : 0 < g) (m : ℝ) :
    IsProbabilityMeasure (twistedLaw s g m N) := by
  rw [twisted_density hN]
  exact isProbabilityMeasure_tilted (tilt_integrable s hg m N)

lemma signed_probability (hN : Odd N) (s : ℝ) (hg : 0 < g) (m : ℝ) :
    IsProbabilityMeasure (signedLaw s g m hN) := by
  have := twisted_probability hN s hg m
  exact Measure.isProbabilityMeasure_map (extend_continuous hN).measurable.aemeasurable

lemma padded_probability (hN : Odd N) (s : ℝ) (hg : 0 < g) (m : ℝ) :
    IsProbabilityMeasure (paddedLaw s g m N) := by
  have := twisted_probability hN s hg m
  exact Measure.isProbabilityMeasure_map (Spec.replace_right _ _).measurable.aemeasurable

lemma coordinate_exp (hN : Odd N) (s : ℝ) (hg : 0 < g) (m b : ℝ) (i : Box N) :
    Integrable (fun x => Real.exp (b * |x i|)) (twistedLaw s g m N) := by
  obtain ⟨C,hC⟩ := tilt_bound s hg m N
  rw [twisted_density hN,integrable_tilted_iff (tilt_integrable s hg m N)]
  have hm : Continuous (fun x : Coordinates N => Real.exp (tilt s g m N x) •
      Real.exp (b * |x i|)) := (tilt_continuous _ _ _ _).rexp.smul (by fun_prop)
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (C+b^2/4))
    (ae_of_all _ fun x => ?_)
  have hi := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [smul_eq_mul,← Real.exp_add,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  nlinarith only [sq_nonneg (b-2*|x i|),sq_abs (x i),hi,hC x]

lemma signed_exp (hN : Odd N) (s : ℝ) (hg : 0 < g) (m b : ℝ) (z : Site) :
    Integrable (fun σ => Real.exp (b * |σ z|)) (signedLaw s g m hN) := by
  have hm : Measurable (fun σ : Spin => Real.exp (b * |σ z|)) := by fun_prop
  rw [signedLaw,integrable_map_measure hm.aestronglyMeasurable
    (extend_continuous hN).measurable.aemeasurable]
  simpa only [Function.comp_def,extend,sign,abs_mul,abs_neg_one_zpow,one_mul] using
    coordinate_exp hN s hg m b (residue hN z)

lemma signed_equal (hN : Odd N) (s g m : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (z : Site) :
    (∫ σ, f (σ z) ∂signedLaw s g m hN) = ∫ σ, f (σ 0) ∂signedLaw s g m hN := by
  have hm : Measurable (SpinTemper.shift z) := measurable_pi_lambda _ fun _ =>
    measurable_pi_apply _
  have hu : Measurable (fun σ : Spin => f (σ 0)) := hf.comp (measurable_pi_apply _)
  have h := integral_map (μ := signedLaw s g m hN) hm.aemeasurable hu.aestronglyMeasurable
  rw [signed_stationary] at h
  simpa only [SpinTemper.shift,zero_add] using h.symm

lemma padded_exp_bound {b C : ℝ} (hN : Odd N) (hg : 0 < g)
    (h : ExpBound (signedLaw s g m hN) b C) : ExpBound (paddedLaw s g m N) b (max 1 C) := by
  have := padded_probability hN s hg m
  intro z
  have hm : Measurable (fun σ : Spin => Real.exp (b * |σ z|)) := by fun_prop
  have ht := (Spec.replace_right (cube (N/2)) 0).measurable
  rw [paddedLaw,integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable,
    integral_map ht.aemeasurable hm.aestronglyMeasurable]
  by_cases hz : z ∈ cube (N/2)
  · have he (x) : replace (cube (N/2)) 0 x z = extend hN x z := by
      rw [replace,dif_pos hz]
      exact (extend_self hN x ⟨z,hz⟩).symm
    have hi := h z
    have hx := (extend_continuous hN).measurable
    rw [signedLaw,integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable,
      integral_map hx.aemeasurable hm.aestronglyMeasurable] at hi
    simp only [Function.comp_def,he]
    exact ⟨hi.1,hi.2.trans (le_max_right ..)⟩
  · have := twisted_probability hN s hg m
    simp [Function.comp_def,replace,hz]

end
end ConformalQFT.Lattice.Mesh
