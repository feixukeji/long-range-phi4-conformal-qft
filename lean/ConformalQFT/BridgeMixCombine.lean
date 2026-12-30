import ConformalQFT.BridgeMixBand

/-! Independent fields on the two bands. The second field is pulled
back to the fine coordinates before the addition. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open Volume (CompactPath wrap blend blend_eval blend_measurable eval_meas)
open DCutoff (eval shift periodicSet)
open private Volume.second_moment from ConformalPhi4.Volume.Split
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5700
set_option Elab.async false

namespace Mix

variable {L n : ℕ} {ε r : ℝ} {G H : Sm} {γ μ : Measure Sm}

lemma gaussian_sum (L n : ℕ) (ε : ℝ) {s : ℝ}
    (hg : Periodic G s γ) (hu : Periodic H r μ) :
    IsGaussianProcess (fun x φ => eval φ x) (combine L ε n γ μ) := by
  have := hu.1
  have := hg.1
  let θ := fun x : R3 => ((L:ℝ)^n)⁻¹ • x
  let c := ((L:ℝ)^n)^(-dim ε)
  refine ⟨fun I => ⟨?_⟩⟩
  let u := fun φ : Sm => I.restrict (fun x => eval φ (θ x))
  let v := fun φ : Sm => I.restrict (fun x => eval φ x)
  have hu' : Measurable u := measurable_pi_lambda _ fun _ => eval_meas _
  have hv : Measurable v := measurable_pi_lambda _ fun _ => eval_meas _
  have h₁ : IsGaussian (μ.map u) := ((hu.2.1.comp_right θ).hasGaussianLaw I).isGaussian_map
  have h₂ : IsGaussian (γ.map v) := (hg.2.1.hasGaussianLaw I).isGaussian_map
  let F : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
    c • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
  have he : v ∘ blend L n (dim ε) = F ∘ Prod.map u v := rfl
  change IsGaussian (((μ.prod γ).map (blend L n (dim ε))).map v)
  rw [Measure.map_map hv (blend_measurable _ _ _),he,
    ← Measure.map_map F.continuous.measurable (hu'.prodMap hv),← Measure.map_prod_map _ _ hu' hv]
  infer_instance

lemma blend_periodic (hl : 1 ≤ L) {φ ζ : Sm} (hp : φ ∈ periodicSet r)
    (hz : ζ ∈ periodicSet (r*((L:ℝ)^n))) (ε : ℝ) :
    blend L n (dim ε) (φ,ζ) ∈ periodicSet (r*((L:ℝ)^n)) := by
  intro x z
  rw [blend_eval,blend_eval,scale_image (dilation_pos hl n)]
  exact congrArg₂ (· + ·) (congrArg (_ * ·) (hp _ z)) (hz x z)

end Mix

theorem Periodic.combine {L n m : ℕ} (hl : 1 ≤ L) (ε : ℝ) {C D E : Sm} {r : ℝ}
    (hr : 0 < r) {γ μ : Measure Sm} (hc : CompactPath (bandOf L ε n C D))
    (hd : CompactPath (bandOf L ε m D E))
    (hg : Periodic (bandOf L ε n C D) (r*((L:ℝ)^n)) γ)
    (hu : Periodic (bandOf L ε m D E) r μ) :
    Periodic (bandOf L ε (n+m) C E) (r*((L:ℝ)^n)) (Bridge.combine L ε n γ μ) := by
  have := hu.1
  have := hg.1
  have hm := blend_measurable L n (dim ε)
  change Periodic _ _ ((μ.prod γ).map (blend L n (dim ε)))
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,Mix.gaussian_sum _ _ _ hg hu,
    fun x => ?_,fun x y => ?_,?_⟩
  · let p := ((L:ℝ)^n)⁻¹ • x
    let c := ((L:ℝ)^n)^(-dim ε)
    have h₁ := ((hu.2.1.hasGaussianLaw_eval p).memLp_two.integrable (by norm_num)).comp_fst γ
    have h₂ := ((hg.2.1.hasGaussianLaw_eval x).memLp_two.integrable (by norm_num)).comp_snd μ
    rw [integral_map hm.aemeasurable (eval_meas x).aestronglyMeasurable]
    simp_rw [blend_eval]
    erw [integral_add (h₁.const_mul c) h₂,integral_const_mul,integral_fun_fst (fun φ => eval φ p),
      integral_fun_snd (fun φ => eval φ x),hu.2.2.1,hg.2.2.1]
    simp
  · rw [integral_map (f := fun φ => eval φ x * eval φ y) hm.aemeasurable
      ((eval_meas x).mul (eval_meas y)).aestronglyMeasurable,Mix.joined_cov hl hr hc hd hg hu]
    exact Volume.second_moment _ _ _ _ _ (hu.2.1.hasGaussianLaw_eval _).memLp_two
      (hu.2.1.hasGaussianLaw_eval _).memLp_two (hg.2.1.hasGaussianLaw_eval _).memLp_two
      (hg.2.1.hasGaussianLaw_eval _).memLp_two (hu.2.2.1 _) (hu.2.2.1 _)
  · refine (ae_map_iff hm.aemeasurable (DCutoff.measurable_periodicSet _)).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.2.2.2.2,
      Measure.quasiMeasurePreserving_snd.ae hg.2.2.2.2] with p hp hz
    exact Mix.blend_periodic hl hp hz ε

end
end ConformalQFT.Lattice.Bridge
