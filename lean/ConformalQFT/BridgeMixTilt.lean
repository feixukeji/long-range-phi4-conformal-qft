import ConformalQFT.BridgeBand
import ConformalPhi4.UV.Marked.Gaussian

/-! A periodic covariance has constant diagonal, including when
several of its images meet the origin. This suffices for the general
Gaussian translation formula for a compact source. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open BMS.FluctuationLaw DCutoff
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

namespace Periodic
variable {G : Sm} {r : ℝ} {γ : Measure Sm} (h : Periodic G r γ)
    {j : E3 → ℝ} (hj : Ward1.BC j) {H : Sm}
    (hc : ∀ x, (∫ φ, (φ : E3 → ℝ) x * smearSource j φ ∂γ) = (H:E3 → ℝ) x)

include h in
lemma centered : UV.Marked.Centered γ (∑' z : Volume.Grid, eval G (shift r z)) := by
  refine ⟨h.2.1.comp_right euclid,fun x => h.2.2.1 (euclid x),fun x => ?_⟩
  have he := h.2.2.2.1 (euclid x) (euclid x)
  rw [sub_self] at he
  simp only [zero_add] at he
  simp only [sq]
  exact he.le

include h hj in
lemma smear_cov (x : E3) :
    (∫ ζ, (ζ:E3 → ℝ) x * smearSource j ζ ∂γ) =
      ∫ y, j y * ∫ ζ, (ζ:E3 → ℝ) x * (ζ:E3 → ℝ) y ∂γ := by
  have := h.1
  rw [h.centered.moment hj x]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (j y * ·)
    (integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)))

include h hj hc in
lemma smear_variance : Var[smearSource j;γ] = smearSource j H := by
  have := h.1
  rw [h.centered.variance hj H hc]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)

include h hj hc in
theorem translate_integral :
    Integrable (fun ζ => Real.exp (smearSource j ζ)) γ ∧
    ∀ F : Sm → ℂ, Integrable (fun ζ => (Real.exp (smearSource j ζ):ℂ) * F ζ) γ →
      Integrable (fun ζ => F (ζ + H)) γ ∧
      (∫ ζ, (Real.exp (smearSource j ζ):ℂ) * F ζ ∂γ) =
        (Real.exp (Var[smearSource j;γ] / 2):ℂ) * ∫ ζ, F (ζ + H) ∂γ := by
  have := h.1
  obtain ⟨hs,hz⟩ := h.centered.source hj
  obtain ⟨ht,he⟩ := Volume.exp_one hs hz
  refine ⟨ht,fun F hi => ?_⟩
  have hu : Integrable F (γ.tilted (smearSource j)) := (integrable_tilted_iff ht F).mpr hi
  have hm : Measurable (fun φ : Sm => φ + H) := measurable_id.add_const H
  have hμ := h.centered.translate hj hc
  rw [hμ] at hu
  refine ⟨hu.comp_measurable hm,?_⟩
  rw [← integral_map hm.aemeasurable hu.aestronglyMeasurable,← hμ,
    integral_tilted,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only
  rw [he,Complex.real_smul,Complex.ofReal_div,← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

end Periodic
end
end ConformalQFT.Lattice.Bridge
