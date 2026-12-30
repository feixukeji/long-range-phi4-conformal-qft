import ConformalPhi4.Volume.TiltJoint
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Cameron-Martin translation for a compactly smeared source on
the periodic Gaussian space. No invertibility of a covariance is used. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical

variable {D : DCutoff} {Δ : ℝ} {L M q : ℕ} {γ : Measure Sm} {j : E3 → ℝ} {H : Sm}
  (hL : 1 ≤ L) (h : D.Gaussian Δ L M q γ) (hj : Ward1.BC j)
  (hH : ∀ x, (∫ φ, (φ : E3 → ℝ) x * smearSource j φ ∂γ) = (H:E3 → ℝ) x)
include hL h hj hH

theorem tilt_points (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) :
    γ.map (fun φ => p (points I (φ+H))) =
      (γ.tilted (smearSource j)).map (fun φ => p (points I φ)) := by
  have := h.1
  have hg : HasGaussianLaw (points I) γ := (h.2.1.comp_right euclid).hasGaussianLaw I
  obtain ⟨hs,hz,_⟩ := smear_gaussian hL h hj
  have he : (fun φ => p (points I (φ+H))) = fun φ => p (points I φ) + p (points I H) :=
    funext fun φ => map_add p (points I φ) (points I H)
  rw [he]
  refine tilt_scalar hs hz (hg.map_fun p) (p.continuous.measurable.comp (points_meas I))
    (points_centered h I p) (smear_joint hL h hj I p) ?_
  let F := fun φ => smearSource j φ • points I φ
  have hi : Integrable F γ := integrable_pi_iff.mpr fun i => hs.memLp_two.integrable_mul
    (h.2.1.hasGaussianLaw_eval (euclid i)).memLp_two
  have hi' : (∫ φ, F φ ∂γ) = points I H := by
    funext i
    refine ((ContinuousLinearMap.proj i : StrongDual ℝ (I → ℝ)).integral_comp_comm hi).symm.trans ?_
    change (∫ φ, smearSource j φ * (φ : E3 → ℝ) i ∂γ) = _
    simp_rw [mul_comm (smearSource j _)]
    exact hH i
  rw [← hi',← p.integral_comp_comm hi]
  simp only [F,map_smul,smul_eq_mul,mul_comm]

theorem tilt_field :
    γ.tilted (smearSource j) = γ.map (fun φ => φ + H) := by
  have := h.1
  have := isProbabilityMeasure_tilted (smear_exp hL h hj).1
  let ev : Sm → E3 → ℝ := Subtype.val
  have hev : Measurable ev := measurable_subtype_coe
  let F := fun φ : Sm => φ + H
  have hf : Measurable F := measurable_id.add_const _
  let μ := γ.tilted (smearSource j)
  let ν := γ.map F
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  have he : μ.map ev = ν.map ev := by
    apply IsProjectiveLimit.unique (P := fun I => (μ.map ev).map I.restrict) (fun I => rfl)
    intro I
    have hI : Measurable (I.restrict : (E3 → ℝ) → I → ℝ) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    change (ν.map ev).map I.restrict = (μ.map ev).map I.restrict
    rw [Measure.map_map hI hev,Measure.map_map hI hev]
    change ν.map (points I) = μ.map (points I)
    have hν := Measure.isProbabilityMeasure_map (μ := ν) (points_meas I).aemeasurable
    have hμ := Measure.isProbabilityMeasure_map (μ := μ) (points_meas I).aemeasurable
    refine Measure.ext_of_charFunDual (funext fun p => ?_)
    rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
      Measure.map_map p.continuous.measurable (points_meas I),
      Measure.map_map p.continuous.measurable (points_meas I)]
    unfold ν
    rw [Measure.map_map (p.continuous.measurable.comp (points_meas I)) hf]
    exact congrArg (fun τ => charFun τ 1) (tilt_points hL h hj hH I p)
  change μ = ν
  ext S hS
  obtain ⟨B,hB,rfl⟩ := hS
  rw [← Measure.map_apply hev hB,he,Measure.map_apply hev hB]

theorem tilt_integral {F : Sm → ℂ}
    (hi : Integrable (fun φ => (Real.exp (smearSource j φ):ℂ) * F φ) γ) :
    Integrable (fun φ => F (φ+H)) γ ∧
    (∫ φ, (Real.exp (smearSource j φ):ℂ) * F φ ∂γ) =
      (Real.exp (Var[smearSource j;γ]/2):ℂ) * ∫ φ, F (φ+H) ∂γ := by
  have := h.1
  have hs := smear_gaussian hL h hj
  obtain ⟨ht,he⟩ := exp_one hs.1 hs.2.1
  have hu : Integrable F (γ.tilted (smearSource j)) := (integrable_tilted_iff ht F).mpr hi
  have hm : Measurable (fun φ : Sm => φ + H) := measurable_id.add_const H
  rw [tilt_field hL h hj hH] at hu
  refine ⟨hu.comp_measurable hm,?_⟩
  rw [← integral_map hm.aemeasurable hu.aestronglyMeasurable,
    ← tilt_field hL h hj hH,integral_tilted,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [he,Complex.real_smul,Complex.ofReal_div,← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

end
end ConformalPhi4.Volume
