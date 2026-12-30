import ConformalQFT.ShellLaw
import ConformalQFT.MeshPatchLimit
import ConformalQFT.WeakAverage

/-! Identify the patch limit with the restriction of the smooth band
law. In particular the same realization can be used on every support. -/
namespace ConformalQFT.Lattice
open MeasureTheory ProbabilityTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff InnerProductSpace Real SchwartzMap FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

theorem Shell.Gaussian.character {P : Measure Sm} {Γ : R3 → ℝ} (h : Shell.Gaussian Γ P)
    {ι : Type} [Fintype ι] (x : ι → E3) (a : ι → ℝ) :
    (∫ φ, Complex.exp (↑(∑ i, a i * (φ : E3 → ℝ) (x i)) * Complex.I) ∂P) =
      Complex.exp (-(↑(∑ i, ∑ j, a i * a j *
        Γ (DCutoff.euclid (x i) - DCutoff.euclid (x j))) : ℂ) / 2) := by
  let Y (φ : Sm) := ∑ i, a i * (φ : E3 → ℝ) (x i)
  obtain ⟨hP,hg,hm,hc⟩ := h
  have hy : HasGaussianLaw Y P := ((hg.comp_right x).smul a).hasGaussianLaw_fun_sum
  have hz : (∫ φ, Y φ ∂P) = 0 := by
    unfold Y
    rw [integral_finsetSum _ fun i _ => (hg.hasGaussianLaw_eval (x i)).integrable.const_mul (a i)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul,hm,mul_zero]
  have hi (i j) : Integrable (fun φ : Sm =>
      a i * (φ : E3 → ℝ) (x i) * (a j * (φ : E3 → ℝ) (x j))) P :=
    ((hg.hasGaussianLaw_eval (x i)).memLp_two.const_mul _).integrable_mul
      ((hg.hasGaussianLaw_eval (x j)).memLp_two.const_mul _)
  have hv : Var[Y;P] = ∑ i, ∑ j, a i * a j * Γ (DCutoff.euclid (x i) - DCutoff.euclid (x j)) := by
    rw [variance_eq_integral hy.aemeasurable,hz]
    simp only [Y,sub_zero,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_sub,← hc,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)
  have ht := charFun_gaussianReal (μ := (∫ φ, Y φ ∂P)) (v := (Var[Y;P]).toNNReal) 1
  rw [← hy.map_eq_gaussianReal] at ht
  rw [charFun_apply,integral_map hy.aemeasurable (by fun_prop),hz,
    Real.coe_toNNReal _ (variance_nonneg _ _),hv] at ht
  simpa [Y,Real.inner_apply,neg_div] using ht

namespace Mesh
open private Cylinder.compact_eq from ConformalQFT.MeshCylinder

private lemma tight_ext {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P Q : ProbabilityMeasure X} {μ : ℕ → ProbabilityMeasure X}
    (ht : IsTightMeasureSet (range fun n => (μ n : Measure X))) (hw : Tendsto μ atTop (𝓝 P))
    (he : ∀ K : Set X, IsCompact K → (P : Measure X) K = (Q : Measure X) K) : P = Q := by
  have hsmall (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ K : Set X, IsCompact K ∧ (P : Measure X) Kᶜ ≤ ε ∧ (Q : Measure X) Kᶜ ≤ ε := by
    obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    have hp : (P : Measure X) Kᶜ ≤ ε :=
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hK.isClosed.isOpen_compl).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb _ ⟨n,rfl⟩))
    refine ⟨K,hK,hp,?_⟩
    rwa [prob_compl_eq_one_sub hK.measurableSet,← he _ hK,← prob_compl_eq_one_sub hK.measurableSet]
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun E hE => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := X),borel_eq_generateFrom_isClosed]
  have bound (R : Measure X) (K : Set X) : R E ≤ R (K ∩ E) + R Kᶜ :=
    (measure_mono (by grind : E ⊆ (K ∩ E) ∪ Kᶜ)).trans (measure_union_le ..)
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨K,hK,hp,_⟩ := hsmall ε (by exact_mod_cast hε)
    exact (bound _ K).trans (add_le_add ((he _ (hK.inter_right hE)).le.trans
      (measure_mono inter_subset_right)) hp)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨K,hK,_,hq⟩ := hsmall ε (by exact_mod_cast hε)
    exact (bound _ K).trans (add_le_add ((he _ (hK.inter_right hE)).ge.trans
      (measure_mono inter_subset_right)) hq)

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s L : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 < L)
    {P : Measure Sm} [IsProbabilityMeasure P]

include hr hB hF in
theorem patch_identify (hP : Shell.Gaussian (Shell.limitKernel F s (Ioc 1 L)) P)
    (X : Finset Blk) :
    Tendsto (fun k => patchLaw X (noise hs hn he hl.le k)) atTop (𝓝 (patchLaw X P)) := by
  obtain ⟨Q,hQ,hchar⟩ := patch_limit hs hr hB hF hn he hl X
  suffices h : Q = patchLaw X P by rwa [← h]
  refine tight_ext (patch_tight hs hr hB hF hn he hl.le X) hQ
    (Cylinder.compact_eq value value_continuous (fun _ _ => value_separates) _ _ ?_)
  intro n p a
  have hc : Continuous (fun φ => ∑ i, a i * value (p i) φ) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (value_continuous _)
  rw [hchar,← hP.character (fun i => (p i).2.val) a]
  unfold patchLaw
  rw [ProbabilityMeasure.coe_mk,integral_map (restrictSmooth_measurable _ _ _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [value_smooth]

end Mesh
end
end ConformalQFT.Lattice
