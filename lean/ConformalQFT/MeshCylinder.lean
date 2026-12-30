import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Ultrafilter

/-! A tight sequence is determined by its limiting finite-dimensional
characteristic functions on a separating family of continuous observations.
Only the finite-dimensional projection spaces need to be complete. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace Cylinder

variable {X I : Type} [MetricSpace X]

/-- Cover the off-diagonal by the open sets where one observation
distinguishes the two entries. The subfamily may itself be empty. -/
private lemma countable_separator [SecondCountableTopology X]
    (v : I → X → ℝ) (hv : ∀ i, Continuous (v i))
    (hsep : ∀ x y, (∀ i, v i x = v i y) → x = y) :
    ∃ J : Set I, J.Countable ∧ Function.Injective (fun x (i : J) => v i.val x) := by
  let U (i : I) : Set (X × X) := {p | v i p.1 ≠ v i p.2}
  have ho (i : I) : IsOpen (U i) :=
    isOpen_ne_fun ((hv i).comp continuous_fst) ((hv i).comp continuous_snd)
  obtain ⟨J, hj, hu⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  refine ⟨J, hj, fun x y h => hsep x y fun i => ?_⟩
  by_contra hi
  have hp : (x,y) ∈ ⋃ j ∈ J, U j := by
    rw [hu]
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨j, hj', hne⟩ := mem_iUnion₂.mp hp
  exact hne (congrFun h ⟨j, hj'⟩)

variable [MeasurableSpace X] [BorelSpace X]

/-- Equality on the product σ-algebra follows from the finite marginals. -/
private lemma map_eq (v : I → X → ℝ) (hv : ∀ i, Continuous (v i))
    (P Q : ProbabilityMeasure X)
    (h : ∀ (n : ℕ) (i : Fin n → I) (a : Fin n → ℝ),
      (∫ x, Complex.exp (↑(∑ j, a j * v (i j) x) * Complex.I) ∂(P : Measure X)) =
        ∫ x, Complex.exp (↑(∑ j, a j * v (i j) x) * Complex.I) ∂(Q : Measure X)) :
    (P : Measure X).map (fun x i => v i x) = (Q : Measure X).map (fun x i => v i x) := by
  classical
  let Y (x : X) (i : I) := v i x
  have hY : Measurable Y := measurable_pi_lambda _ fun i => (hv i).measurable
  refine IsProjectiveLimit.unique (P := fun E => ((Q : Measure X).map Y).map E.restrict)
    ?_ (fun _ => rfl)
  intro E
  change ((P : Measure X).map Y).map E.restrict = ((Q : Measure X).map Y).map E.restrict
  have hE : Measurable (fun y : I → ℝ => E.restrict y) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [Measure.map_map hE hY, Measure.map_map hE hY]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let e := (Fintype.equivFin E).symm
  let a (i : E) := L (Pi.single i 1)
  have hL (x : X) : L ((E.restrict ∘ Y) x) = ∑ j, a (e j) * v (e j).val x := by
    have he : (E.restrict ∘ Y) x = ∑ i : E, v i.val x • (Pi.single i 1 : E → ℝ) := by
      funext i
      simp [Function.comp, Finset.restrict, Y, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [he, map_sum, e.sum_comp (fun i : E => a i * v i.val x)]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (hE.comp hY).aemeasurable (by fun_prop),
    integral_map (hE.comp hY).aemeasurable (by fun_prop)]
  simp only [hL]
  exact h _ (fun j => (e j).val) (fun j => a (e j))

private lemma compact_eq [SecondCountableTopology X] (v : I → X → ℝ) (hv : ∀ i, Continuous (v i))
    (hsep : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (P Q : ProbabilityMeasure X)
    (h : ∀ (n : ℕ) (i : Fin n → I) (a : Fin n → ℝ),
      (∫ x, Complex.exp (↑(∑ j, a j * v (i j) x) * Complex.I) ∂(P : Measure X)) =
        ∫ x, Complex.exp (↑(∑ j, a j * v (i j) x) * Complex.I) ∂(Q : Measure X))
    (K : Set X) (hK : IsCompact K) : (P : Measure X) K = (Q : Measure X) K := by
  obtain ⟨J, hj, hinj⟩ := countable_separator v hv hsep
  let : Countable J := hj.to_subtype
  let Y (x : X) (i : J) := v i.val x
  have hpre : Y ⁻¹' (Y '' K) = K := Set.preimage_image_eq K hinj
  have hc : Continuous Y := continuous_pi fun i => hv i.val
  have hm : MeasurableSet (Y '' K) := (hK.image hc).measurableSet
  have he : (P : Measure X).map Y = (Q : Measure X).map Y :=
    map_eq (fun i : J => v i.val) (fun i => hv i.val) P Q
      (fun n i a => h n (fun j => (i j).val) a)
  have hu := congrArg (fun ρ : Measure (J → ℝ) => ρ (Y '' K)) he
  simpa only [Measure.map_apply hc.measurable hm, hpre] using hu

variable {μ : ℕ → ProbabilityMeasure X} {P Q : ProbabilityMeasure X}

/-- The small complement of a common compact set stays small at a
cluster point by the open-set inequality of Portmanteau. -/
private lemma closed_le (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure X))))
    (hp : MapClusterPt P atTop μ)
    (he : ∀ K : Set X, IsCompact K → (P : Measure X) K = (Q : Measure X) K)
    (F : Set X) (hf : IsClosed F) : (P : Measure X) F ≤ (Q : Measure X) F := by
  obtain ⟨u, -, hu⟩ := mapClusterPt_iff_ultrafilter.mp hp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨K, hk, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε
    (by exact_mod_cast hε)
  have htail : (P : Measure X) Kᶜ ≤ ε :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu hk.isClosed.isOpen_compl).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb _ ⟨n, rfl⟩))
  calc
    _ ≤ (P : Measure X) ((K ∩ F) ∪ Kᶜ) := measure_mono (by grind)
    _ ≤ (P : Measure X) (K ∩ F) + (P : Measure X) Kᶜ := measure_union_le _ _
    _ ≤ _ := add_le_add ((he _ (hk.inter_right hf)).le.trans (measure_mono inter_subset_right)) htail

private lemma cluster_eval (hp : MapClusterPt P atTop μ) (g : X → ℝ) (hg : Continuous g)
    {c : ℂ} (h : Tendsto (fun k => ∫ x, Complex.exp (↑(g x) * Complex.I) ∂(μ k : Measure X))
      atTop (𝓝 c)) :
    (∫ x, Complex.exp (↑(g x) * Complex.I) ∂(P : Measure X)) = c := by
  let f : X →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp (↑(g x) * Complex.I)) (by fun_prop) 1
    (fun x => (Complex.norm_exp_ofReal_mul_I (g x)).le)
  obtain ⟨u, hu, hu'⟩ := mapClusterPt_iff_ultrafilter.mp hp
  exact tendsto_nhds_unique
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hu' f) (h.mono_left hu)

end Cylinder

theorem cylinder_limit {X I : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (v : I → X → ℝ) (hv : ∀ i, Continuous (v i))
    (hsep : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (μ : ℕ → ProbabilityMeasure X) (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure X))))
    (hc : ∀ (n : ℕ) (i : Fin n → I) (a : Fin n → ℝ), ∃ c : ℂ,
      Tendsto (fun k => ∫ x, Complex.exp (↑(∑ j, a j * v (i j) x) * Complex.I)
        ∂(μ k : Measure X)) atTop (𝓝 c)) :
    ∃ P : ProbabilityMeasure X, Tendsto μ atTop (𝓝 P) := by
  have hk : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine ht.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hm : ∀ᶠ n in atTop, μ n ∈ closure (Set.range μ) :=
    Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨P, _, hp⟩ := hk.exists_mapClusterPt_of_frequently hm.frequently
  refine ⟨P, hk.tendsto_nhds_of_unique_mapClusterPt hm fun Q _ hq => ?_⟩
  have he : ∀ K : Set X, IsCompact K → (P : Measure X) K = (Q : Measure X) K := by
    refine Cylinder.compact_eq v hv hsep P Q fun n i a => ?_
    obtain ⟨c, h⟩ := hc n i a
    have hg : Continuous (fun x => ∑ j, a j * v (i j) x) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hv (i j))
    exact (Cylinder.cluster_eval hp _ hg h).trans (Cylinder.cluster_eval hq _ hg h).symm
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hf => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  exact le_antisymm (Cylinder.closed_le ht hq (fun K hK => (he K hK).symm) F hf)
    (Cylinder.closed_le ht hp he F hf)

end ConformalQFT.Lattice.Mesh
