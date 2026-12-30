import ConformalQFT.MeshCompact
import ConformalQFT.MeshEvaluate
import ConformalQFT.MeshCylinder
import ConformalQFT.MeshFluctuation

/-! Weak convergence of the interpolated fluctuations in the local
Sobolev topology. Ten derivatives control a compact subset of the
six-derivative space; continuity and separation by point evaluations
identify the limiting Gaussian law. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff SchwartzMap FourierTransform Real ENNReal BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1700000

scoped instance blockMeas (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
scoped instance blockBorel (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩
scoped instance blockCountable (x : Blk) : SecondCountableTopology (BlockL2 x) :=
  Lp.SecondCountableTopology

def patchLaw (X : Finset Blk) (P : Measure Sm) [IsProbabilityMeasure P] :
    ProbabilityMeasure (Patch X) :=
  ⟨P.map (restrictSmooth 6 (by decide) X),
    Measure.isProbabilityMeasure_map (restrictSmooth_measurable _ _ _).aemeasurable⟩

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s L : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 ≤ L)

include hr hB hF in
theorem jet_trace :
    ∃ C > (0:ℝ), ∀ k : ℕ, ∀ x : Blk, ∀ a ∈ mi 10,
      Integrable (qI x (pa a)) (noise hs hn he hl k) ∧
      (∫ φ, qI x (pa a) φ ∂noise hs hn he hl k) ≤ C := by
  obtain ⟨C,hC,h⟩ := jet_bound hs hr hB hF hn
  refine ⟨C,hC,fun k x a ha => ?_⟩
  let P := noise hs hn he hl k
  let f (φ : Sm) (y : E3) := (pa a φ : E3 → ℝ) y ^ 2
  let μ := (MeasureTheory.volume : Measure E3).restrict (cb x)
  have hm : Measurable (Function.uncurry f) :=
    (joint_meas.comp (((pa_meas a).comp measurable_fst).prodMk measurable_snd)).pow_const 2
  have hd (y) : ‖∫ φ, f φ y ∂P‖ ≤ C := by
    simp only [f,sq,P,noise_cov,Real.norm_eq_abs]
    exact (h s he L hl k a ha).2.1 _ _
  have hi : Integrable (Function.uncurry f) (P.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
      ((noise_gaussian hs hn he hl k a).hasGaussianLaw_eval y).memLp_two.integrable_sq,?_⟩
    refine Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      C (ae_of_all _ fun y => ?_)
    simpa only [Function.uncurry,f,Real.norm_of_nonneg (sq_nonneg _)] using hd y
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ φ, ∫ y, f φ y ∂μ ∂P) ≤ _
  rw [integral_integral_swap hi]
  exact (integral_mono hi.integral_prod_right (integrable_const C) fun y =>
    (le_abs_self _).trans (hd y)).trans_eq (by simp [μ])

def totalCost (X : Finset Blk) (φ : Sm) := ∑ x ∈ X, ∑ a ∈ mi 10, qI x (pa a) φ

private lemma cost_nonneg (X : Finset Blk) (φ : Sm) : 0 ≤ totalCost X φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => qI_nonneg _ _ _

private lemma cost_single {X : Finset Blk} {x : Blk} {a : MultiIndex}
    (hx : x ∈ X) (ha : a ∈ mi 10) (φ : Sm) : qI x (pa a) φ ≤ totalCost X φ :=
  (Finset.single_le_sum (f := fun b => qI x (pa b) φ) (fun _ _ => qI_nonneg _ _ _) ha).trans
    (Finset.single_le_sum (f := fun y => ∑ b ∈ mi 10, qI y (pa b) φ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => qI_nonneg _ _ _) hx)

include hr hB hF in
theorem patch_tight (X : Finset Blk) :
    IsTightMeasureSet (range (fun k => (patchLaw X (noise hs hn he hl k) : Measure (Patch X)))) := by
  obtain ⟨C,hC,h⟩ := jet_trace hs hr hB hF hn he hl
  let A := ∑ _x ∈ X, ∑ _a ∈ mi 10, C
  have hu (k) : Integrable (totalCost X) (noise hs hn he hl k) ∧
      (∫ φ, totalCost X φ ∂noise hs hn he hl k) ≤ A := by
    have hi (x : Blk) := integrable_finsetSum (mi 10) (fun a ha => (h k x a ha).1)
    refine ⟨integrable_finsetSum X fun x _ => hi x,?_⟩
    unfold totalCost
    rw [integral_finsetSum X fun x _ => hi x]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun a ha => (h k x a ha).1]
    exact Finset.sum_le_sum fun a ha => (h k x a ha).2
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun δ hδ => ?_
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (A/n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  obtain ⟨n,hn',hnδ⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually_le_const hδ)).exists
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  refine ⟨_,compact_restrictions X n,?_⟩
  rintro _ ⟨k,rfl⟩
  let P := noise hs hn he hl k
  let U := {φ | (n:ℝ) ≤ totalCost X φ}
  have hm : P.real U ≤ A/n := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (cost_nonneg X))
      (hu k).1 (n:ℝ)).trans (hu k).2
  change P.map (restrictSmooth 6 (by decide) X) _ ≤ δ
  rw [Measure.map_apply (restrictSmooth_measurable _ _ _)
    (compact_restrictions X n).measurableSet.compl]
  refine le_trans (measure_mono ?_ : _ ≤ P U) ?_
  · intro φ hφ
    by_contra! hlt
    exact hφ (subset_closure ⟨φ,rfl,fun x hx a ha => (cost_single hx ha φ).trans (le_of_not_ge hlt)⟩)
  rw [← ofReal_measureReal (μ := P)]
  exact (ENNReal.ofReal_le_ofReal hm).trans hnδ

include hr hB hF in
theorem patch_limit (hL : 1 < L) (X : Finset Blk) :
    ∃ P : ProbabilityMeasure (Patch X),
      Tendsto (fun k => patchLaw X (noise hs hn he hL.le k)) atTop (𝓝 P) ∧
      ∀ (n : ℕ) (p : Fin n → Mark X) (a : Fin n → ℝ),
        (∫ φ, Complex.exp (↑(∑ i, a i * value (p i) φ) * Complex.I) ∂(P : Measure (Patch X))) =
        Complex.exp (-(↑(∑ i, ∑ j, a i * a j * Shell.limitKernel F s (Ioc 1 L)
          (DCutoff.euclid (p i).2.val - DCutoff.euclid (p j).2.val)) : ℂ) / 2) := by
  let μ (k) := patchLaw X (noise hs hn he hL.le k)
  have ht (n : ℕ) (p : Fin n → Mark X) (a : Fin n → ℝ) :
      Tendsto (fun k => ∫ φ, Complex.exp (↑(∑ i, a i * value (p i) φ) * Complex.I)
          ∂(μ k : Measure (Patch X))) atTop
        (𝓝 (Complex.exp (-(↑(∑ i, ∑ j, a i * a j * Shell.limitKernel F s (Ioc 1 L)
          (DCutoff.euclid (p i).2.val - DCutoff.euclid (p j).2.val)) : ℂ) / 2))) := by
    refine (noise_character_limit hs hr hn he hL (fun i => (p i).2.val) a).congr fun k => ?_
    have hc : Continuous (fun φ => ∑ i, a i * value (p i) φ) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (value_continuous _)
    unfold μ patchLaw
    rw [ProbabilityMeasure.coe_mk,integral_map (restrictSmooth_measurable _ _ _).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [value_smooth]
  obtain ⟨P,hP⟩ := cylinder_limit value value_continuous (fun _ _ => value_separates) μ
    (patch_tight hs hr hB hF hn he hL.le X) (fun n p a => ⟨_,ht n p a⟩)
  refine ⟨P,hP,fun n p a => ?_⟩
  let g (φ : Patch X) := ∑ i, a i * value (p i) φ
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (value_continuous _)
  let f : Patch X →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun φ => Complex.exp (↑(g φ) * Complex.I)) (by fun_prop) 1
    fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  exact tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hP f)
    (ht n p a)

end
end ConformalQFT.Lattice.Mesh
