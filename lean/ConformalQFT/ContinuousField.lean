import ConformalQFT.ReflectedGaussian
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Reflection invariance of the Gaussian measure on continuous fields, and
local measurability of integrals of the sample path. -/
open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ComplexOrder
namespace ConformalQFT
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000

abbrev Sample := ContinuousMap R3 ℝ
scoped instance sampleMeas : MeasurableSpace Sample := borel _
scoped instance sampleBorel : BorelSpace Sample := ⟨rfl⟩

namespace Sample

def obs (x : R3) (ω : Sample) := ω x
lemma measurable_obs (x) : Measurable (obs x) :=
  (continuous_eval_const (F := Sample) x).measurable

def bounce (H : Plane) : Sample → Sample :=
  fun ω => ω.comp ⟨H.θ,H.linear.continuous.add continuous_const⟩

lemma continuous_bounce (H : Plane) : Continuous (bounce H) :=
  ContinuousMap.continuous_precomp _

@[simp] theorem bounce_apply (H : Plane) (ω : Sample) (x : R3) : bounce H ω x = ω (H.θ x) :=
  rfl

@[simp] theorem bounce_twice (H : Plane) (ω : Sample) : bounce H (bounce H ω) = ω :=
  ContinuousMap.ext fun x => congrArg ω (H.involutive x)

theorem evaluations_generate :
    borel Sample ≤ MeasurableSpace.comap (fun ω x => obs x ω) MeasurableSpace.pi := by
  obtain ⟨D,hD,hden⟩ := TopologicalSpace.exists_countable_dense R3
  let _ : Countable D := hD.to_subtype
  let E : Sample → D → ℝ := fun ω x => ω x.val
  have hc : Continuous E := continuous_pi fun _ => continuous_eval_const _
  have inj : Function.Injective E := by
    intro u v huv
    have he : EqOn (⇑u) (⇑v) D := fun x hx => congrFun huv ⟨x,hx⟩
    exact ContinuousMap.ext fun x => he.closure u.continuous v.continuous (hden x)
  have eq : MeasurableSpace.comap E MeasurableSpace.pi = borel Sample :=
    (hc.measurableEmbedding inj).comap_eq
  rw [← eq]
  let _ : MeasurableSpace Sample := MeasurableSpace.comap (fun ω x => obs x ω) MeasurableSpace.pi
  have he : Measurable (fun ω x => obs x ω) := Measurable.of_comap_le le_rfl
  exact (show Measurable E from measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.val).comp he).comap_le

variable {μ : Measure Sample} {K : R3 → R3 → ℝ}

theorem invariant [IsProbabilityMeasure μ] (g : GaussianCoordinates μ obs K)
    (H : Plane) (hk : ∀ x y, K (H.θ x) (H.θ y) = K x y) :
    MeasurePreserving (bounce H) μ μ := by
  have hm := (continuous_bounce H).measurable
  have := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  refine ⟨hm,?_⟩
  let Y := fun ω x => obs x ω
  have hY : Measurable Y := measurable_pi_lambda _ measurable_obs
  suffices h : (μ.map (bounce H)).map Y = μ.map Y by
    ext A hA
    obtain ⟨B,hB,rfl⟩ := evaluations_generate A hA
    rw [← Measure.map_apply hY hB,h,Measure.map_apply hY hB]
  refine IsProjectiveLimit.unique (P := fun I => ((μ.map (bounce H)).map Y).map I.restrict)
    (fun I => rfl) fun I => ?_
  have hI : Measurable (fun y : R3 → ℝ => I.restrict y) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  change (μ.map Y).map I.restrict = ((μ.map (bounce H)).map Y).map I.restrict
  rw [Measure.map_map hI hY,Measure.map_map hI hY,Measure.map_map (hI.comp hY) hm]
  refine Measure.ext_of_charFunDual ?_
  funext l
  let a := fun i : I => l (Pi.single i 1)
  have key (ω : Sample) : l ((I.restrict ∘ Y) ω) = ∑ i : I, a i * obs i.val ω := by
    have hy : (I.restrict ∘ Y) ω = ∑ i : I, obs i.val ω • (Pi.single i 1 : I → ℝ) := by
      funext i
      simp [Function.comp,Finset.restrict,Y,Finset.sum_apply,Pi.single_apply]
    rw [hy,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have he (f : Sample → Sample) (hf : Measurable f) :
      charFunDual (μ.map ((I.restrict ∘ Y) ∘ f)) l =
      ∫ ω, phase (∑ i : I, a i * obs i.val (f ω)) ∂μ := by
    rw [charFunDual_apply,integral_map ((hI.comp hY).comp hf).aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun ω => congrArg phase (key (f ω)))
  have h₁ := he id measurable_id
  have h₂ := he (bounce H) hm
  rw [Function.comp_id] at h₁
  rw [h₁,h₂]
  have h₁' := g.finite (fun i : I => i.val) a
  have h₂' := g.finite (fun i : I => H.θ i.val) a
  simp only [hk] at h₂'
  exact h₁'.trans h₂'.symm

@[instance_reducible] def onSet (U : Set R3) : MeasurableSpace Sample :=
  MeasurableSpace.comap (fun ω (x : U) => ω x.val) MeasurableSpace.pi

lemma onSet_le (U : Set R3) : onSet U ≤ borel Sample :=
  (show Measurable (fun ω : Sample => fun x : U => ω x.val) from
    measurable_pi_lambda _ fun _ => measurable_obs _).comap_le

lemma obs_local {U : Set R3} {x : R3} (hx : x ∈ U) : Measurable[onSet U] (obs x) := by
  have hm : Measurable[onSet U] (fun ω : Sample => fun x : U => ω x.val) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨x,hx⟩ : U)).comp hm

lemma integral_local {U : Set R3} (hU : MeasurableSet U) (g : R3 → ℝ → ℝ)
    (hg : Measurable (Function.uncurry g)) :
    Measurable[onSet U] (fun ω : Sample => ∫ x in U, g x (ω x)) := by
  let _ : MeasurableSpace Sample := onSet U
  have he : Measurable (fun p : U × Sample => p.2 p.1.val) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x : U => obs x.val)
      (fun ω => ω.continuous.comp continuous_subtype_val) (fun x => obs_local x.property)
  have hi : Measurable (fun p : Sample × U => g p.2.val (p.1 p.2.val)) :=
    hg.comp ((measurable_subtype_coe.comp measurable_snd).prodMk (he.comp measurable_swap))
  rcases U.eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp only [h,setIntegral_empty]; exact measurable_const
  classical
  let _ : DecidablePred U := fun x => Classical.propDecidable (x ∈ U)
  let proj (x : R3) : U := if hx : x ∈ U then ⟨x,hx⟩ else ⟨b,hb⟩
  have hp : Measurable proj := by
    rw [← (MeasurableEmbedding.subtype_coe hU).measurable_comp_iff]
    convert measurable_id.ite hU (measurable_const (a := b)) using 1
    funext x
    by_cases hx : x ∈ U
    · exact (congrArg Subtype.val (dif_pos hx : proj x = ⟨x,hx⟩)).trans (if_pos hx).symm
    · exact (congrArg Subtype.val (dif_neg hx : proj x = ⟨b,hb⟩)).trans (if_neg hx).symm
  have hh := StronglyMeasurable.integral_prod_right (ν := volume.restrict U)
    (f := fun (ω : Sample) (x : R3) => g (proj x).val (ω (proj x).val))
    (hi.comp (measurable_fst.prodMk (hp.comp measurable_snd))).stronglyMeasurable
  convert hh.measurable using 1
  funext ω
  exact setIntegral_congr_fun hU fun x hx => by simp [proj,hx]

end Sample
end
end ConformalQFT
