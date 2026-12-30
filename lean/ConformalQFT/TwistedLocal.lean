import ConformalQFT.TwistedLift
import ConformalPhi4.Volume.LiftFormula

/-! Restriction of the signed smooth field to a lifted region, and
factorization at disjoint coarse covers on the quotient. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ProbabilityTheory Set ConformalPhi4 Flow Flow.FC BMS Polymer Reblock
open Volume (InBox Adj Lift reduce observe liftedRegion measurable_observe localRing)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
set_option Elab.async false

variable {a L : ℕ} {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 3 ≤ a)
    {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid}

include hB hF hn he hl in
theorem box_indep (k : ℕ) {Y : Finset (Volume.Site a)} (hap : Apart Adj X Y) :
    IndepFun (observe (Volume.region L X)) (observe (Volume.region L Y))
      (boxNoise hs F s ha ho k) := by
  let γ := boxNoise hs F s ha ho k
  let φ (x : Volume.region L X) (ζ : Sm) := DCutoff.eval ζ x
  let ψ (x : Volume.region L Y) (ζ : Sm) := DCutoff.eval ζ x
  have hg : IsGaussianProcess (fun x ζ => DCutoff.eval ζ x) γ := twisted_gaussian hs _ _ _
  have hg' : IsGaussianProcess (Sum.elim φ ψ) γ := by
    let p : (Volume.region L X) ⊕ (Volume.region L Y) → R3 := Sum.elim Subtype.val Subtype.val
    have h : Sum.elim φ ψ = (fun x ζ => DCutoff.eval ζ x) ∘ p := by
      funext i; cases i <;> rfl
    rw [h]
    exact hg.comp_right p
  refine hg'.indepFun_of_covariance_eq_zero
    (fun x => (ev_meas_at x.val.ofLp).aemeasurable) (fun x => (ev_meas_at x.val.ofLp).aemeasurable) ?_
  intro x y
  have hx : HasGaussianLaw (φ x) γ := hg.hasGaussianLaw_eval x.val
  have hy : HasGaussianLaw (ψ y) γ := hg.hasGaussianLaw_eval y.val
  rw [covariance_eq_sub hx.memLp_two hy.memLp_two,
    show (∫ ζ, φ x ζ ∂γ) = 0 from twisted_mean hs _ _ _ _,zero_mul,sub_zero]
  exact box_zero ha ho hs hB hF hn he hl k hap x.property y.property

include hB hF hn he hl in
theorem box_fluct (k : ℕ) :
    let γ := boxNoise hs F s ha ho k
    Fluct (Adj (a := a)) (Pi.constRingHom Sm ℂ) (fun f => ∫ ζ, f ζ ∂γ)
      (fun f => Integrable f γ) (localRing L) := by
  intro γ
  refine {
    const := fun a b => integral_const_mul a b
    one := by change (∫ _ : Sm, (1:ℂ) ∂γ) = 1; simp [γ]
    int_zero := integrable_zero _ _ _
    int_add := fun ha hb => ha.add hb
    int_const := fun a {_} hb => hb.const_mul a
    add := fun ha hb => integral_add ha hb
    mono := ?_
    indep := ?_ }
  · rintro X Y hXY _ ⟨G,hG,rfl⟩
    have hi : Volume.region L X ⊆ Volume.region L Y := by
      rintro x ⟨u,hu,hx⟩
      exact ⟨u,hXY hu,hx⟩
    let r (z : Volume.region L Y → ℝ) (x : Volume.region L X) := z ⟨x.val,hi x.property⟩
    exact ⟨G ∘ r,hG.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _),rfl⟩
  · rintro X Y hap _ ⟨G,hG,rfl⟩ _ ⟨H,hH,rfl⟩
    exact ((box_indep hs hB hF hn he ha ho hl k hap).comp hG hH).integral_mul_eq_mul_integral
      (hG.comp (measurable_observe _)).aestronglyMeasurable
      (hH.comp (measurable_observe _)).aestronglyMeasurable

include hB hF hl hsize in
theorem box_law (k : ℕ) (h : Lift X f) :
    (boxNoise hs F s ha ho k).map (observe (liftedRegion L X f)) =
      (noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k).map
        (observe (liftedRegion L X f)) := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  refine Volume.observe_eq (twisted_gaussian hs _ _ _)
    ((noise_gaussian_values hs hn he hL k).comp_right (WithLp.ofLp : R3 → E3))
    (fun x _ => twisted_mean hs _ _ _ _) (fun x _ => ?_) (fun x hx y hy => ?_)
  · simpa only [pa_zero] using! noise_mean hs hn he hL k 0 x.ofLp
  · exact (box_lift ha ho hs hB hF hn he hl hsize k h hx hy).trans
      (noise_values hs hn he hL k x.ofLp y.ofLp).symm

include hB hF hl hsize in
theorem box_integral (k : ℕ) (h : Lift X f)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {G : Sm → E}
    (hm : Measurable[MeasurableSpace.comap (observe (liftedRegion L X f)) inferInstance] G) :
    let γ := boxNoise hs F s ha ho k
    let μ := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    (Integrable G γ ↔ Integrable G μ) ∧ (∫ ζ, G ζ ∂γ) = ∫ ζ, G ζ ∂μ := by
  intro γ μ
  obtain ⟨H,hH,rfl⟩ := hm.exists_eq_measurable_comp
  have heq := box_law hs hB hF hn he ha ho hl hsize k h
  constructor
  · rw [← integrable_map_measure hH.aestronglyMeasurable (measurable_observe _).aemeasurable,
      show γ.map _ = μ.map _ from heq,
      integrable_map_measure hH.aestronglyMeasurable (measurable_observe _).aemeasurable]
  simp only [Function.comp_apply]
  rw [← integral_map (measurable_observe _).aemeasurable hH.aestronglyMeasurable,
    show γ.map _ = μ.map _ from heq,
    integral_map (measurable_observe _).aemeasurable hH.aestronglyMeasurable]

def SignedCopy (L : ℕ) (X : Finset (Volume.Site a)) (f : Volume.Site a → Volume.Grid)
    (g g' : Sm → ℂ) : Prop :=
  (∀ ζ, twistedField ((a:ℝ)*L) ζ → g ζ = g' ζ) ∧
  Measurable[MeasurableSpace.comap (observe (liftedRegion L X f)) inferInstance] g'

lemma signed_copy (h : Lift X f) {g : Sm → ℂ} (hg : g ∈ localRing L X) :
    ∃ g', SignedCopy L X f g g' := by
  obtain ⟨G,hG,rfl⟩ := hg
  choose z hz using fun x : Volume.region L X => h.point x.property
  let p : Volume.region L X → liftedRegion L X f := fun x => ⟨_,hz x⟩
  let H := fun u : liftedRegion L X f → ℝ => G (fun x => (-1:ℝ)^(z x 1)*u (p x))
  have hm : Measurable H := hG.comp
    (measurable_pi_lambda _ fun _ => measurable_const.mul (measurable_pi_apply _))
  refine ⟨H ∘ observe (liftedRegion L X f),?_,hm.comp (Measurable.of_comap_le le_rfl)⟩
  intro ζ hζ
  refine congrArg G (funext fun x => ?_)
  change DCutoff.eval ζ x.val = (-1:ℝ)^(z x 1) *
    DCutoff.eval ζ (x.val+DCutoff.shift ((a:ℝ)*L) (z x))
  rw [hζ]
  simp only [neg_one_zpow_eq_ite]
  split <;> simp

lemma SignedCopy.mul {g g' k k' : Sm → ℂ} (hg : SignedCopy L X f g g')
    (hk : SignedCopy L X f k k') : SignedCopy L X f (g*k) (g'*k') :=
  ⟨fun ζ hζ => congrArg₂ (· * ·) (hg.1 ζ hζ) (hk.1 ζ hζ),hg.2.mul hk.2⟩

lemma SignedCopy.prod {ι : Type} {g g' : ι → Sm → ℂ} (S : Finset ι)
    (h : ∀ i ∈ S, SignedCopy L X f (g i) (g' i)) :
    SignedCopy L X f (∏ i ∈ S, g i) (∏ i ∈ S, g' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact ⟨fun _ _ => rfl,measurable_const⟩
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

include hB hF hl hsize in
theorem signed_average (k : ℕ) (h : Lift X f) {g g' : Sm → ℂ}
    (hg : SignedCopy L X f g g') :
    (∫ ζ, g ζ ∂boxNoise hs F s ha ho k) =
      ∫ ζ, g' ζ ∂noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k := by
  exact (integral_congr_ae ((box_twisted ha ho hs F s k).mono hg.1)).trans
    (box_integral hs hB hF hn he ha ho hl hsize k h hg.2).2

end
end ConformalQFT.Lattice.Mesh
