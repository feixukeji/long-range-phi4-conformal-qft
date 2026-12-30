import ConformalQFT.MeshFluctuation
import ConformalQFT.MeshSchur
import ConformalPhi4.WardBoxIndependence

/-! Independence for disjoint closed coarse covers. The separation of
their fine cubes dominates the interpolation range already at depth zero. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open Polymer Reblock Extraction Cluster Step DCutoff
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1200000

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hB hF in
theorem noise_independent {s : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5)) {L : ℕ} (ho : Odd L)
    (hL : 43 ≤ L) (k : ℕ) {X Y : Finset Blk} (hap : Apart (Tch L) X Y) :
    IndepFun (BoxStep.observe (BoxStep.region L X)) (BoxStep.observe (BoxStep.region L Y))
      (noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  let P := noise hs hn he hl k
  let f (x : BoxStep.region L X) (φ : Sm) := (φ : E3 → ℝ) x.val
  let g (y : BoxStep.region L Y) (φ : Sm) := (φ : E3 → ℝ) y.val
  have hG := noise_gaussian_values hs hn he hl k
  have hg : IsGaussianProcess (Sum.elim f g) P := by
    let p : (BoxStep.region L X) ⊕ (BoxStep.region L Y) → E3 := Sum.elim Subtype.val Subtype.val
    have eq : Sum.elim f g = (fun x (φ : Sm) => (φ : E3 → ℝ) x) ∘ p := by
      funext j; cases j <;> rfl
    rw [eq]
    exact hG.comp_right p
  refine hg.indepFun_of_covariance_eq_zero (fun x => (ev_meas_at x.val).aemeasurable)
    (fun y => (ev_meas_at y.val).aemeasurable) ?_
  intro p q
  have hp : HasGaussianLaw (f p) P := hG.hasGaussianLaw_eval p.val
  have hq : HasGaussianLaw (g q) P := hG.hasGaussianLaw_eval q.val
  have hmean : (∫ φ, f p φ ∂P) = 0 := by
    simpa only [pa_zero] using noise_mean hs hn he hl k 0 p.val
  rw [covariance_eq_sub hp.memLp_two hq.memLp_two,hmean,zero_mul,sub_zero]
  refine (noise_values hs hn he hl k p.val q.val).trans ?_
  have hsep : (L:ℝ) ≤ euclideanLength (p.val-q.val) := by
    obtain ⟨x,hx,hX,hp'⟩ := p.property
    obtain ⟨y,hy,hY,hq'⟩ := q.property
    exact le_of_not_gt fun h => hap _ hX _ hY (BoxStep.close_contact ho hx hy hp' hq' h)
  have hd : spacing L k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have hr : (L:ℝ)/32 + 40*spacing L k < ‖euclid p.val - euclid q.val‖ := by
    change (L:ℝ)/32 + 40*spacing L k < euclideanLength (p.val - q.val)
    linarith [show (43:ℝ) ≤ L by exact_mod_cast hL]
  exact Schur.fluctuation_range hs hB hF (show s ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith [he.1],by linarith [he.2]⟩) hl ((3-2*s)/2) k (0 : Fin 0 → R3)
    (0 : Fin 0 → R3) _ _ hr

include hB hF in
theorem noise_fluct {s : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5)) {L : ℕ} (ho : Odd L)
    (hL : 43 ≤ L) (k : ℕ) :
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Fluct (Tch L) (Pi.constRingHom Sm ℂ) (fun f => ∫ φ, f φ ∂P)
      (fun f => Integrable f P) (BoxStep.ringAt L) := by
  intro P
  refine {
    const := fun a b => integral_const_mul a b
    one := by change (∫ _ : Sm, (1 : ℂ) ∂P) = 1; simp
    int_zero := integrable_zero _ _ _
    int_add := fun ha hb => ha.add hb
    int_const := fun a {_} hb => hb.const_mul a
    add := fun ha hb => integral_add ha hb
    mono := ?_
    indep := ?_ }
  · rintro X Y hXY _ ⟨F,hF,rfl⟩
    have hsub : BoxStep.region L X ⊆ BoxStep.region L Y := by
      rintro x ⟨u,hu,hx,h⟩
      exact ⟨u,hu,hXY hx,h⟩
    let r (f : BoxStep.region L Y → ℝ) (x : BoxStep.region L X) := f ⟨x.val,hsub x.property⟩
    exact ⟨F ∘ r,hF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _),rfl⟩
  · rintro X Y hap _ ⟨U,hU,rfl⟩ _ ⟨G,hG,rfl⟩
    exact ((noise_independent hs hB hF hn he ho hL k hap).comp hU hG).integral_mul_eq_mul_integral
      (hU.comp (BoxStep.measurable_observe _)).aestronglyMeasurable
      (hG.comp (BoxStep.measurable_observe _)).aestronglyMeasurable

end
end ConformalQFT.Lattice.Mesh
