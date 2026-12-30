import ConformalPhi4.Volume.Nonwinding
import ConformalPhi4.Volume.Step

/-! Transport of local observables from all periodic copies of X to a single
lift. In particular the same lift works for an entire compatible product. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS Classical

variable {L a : ℕ} {X : Finset (Site a)} {f : Site a → Grid}

/-- Move a point in any periodic copy into the chosen lift. No measurability
of the choice in the spatial argument is needed for the product σ-algebra. -/
lemma Lift.point (h : Lift X f) {r : R3} (hr : r ∈ region L X) :
    ∃ z : Grid, r + DCutoff.shift ((a:ℝ)*L) z ∈ liftedRegion L X f := by
  obtain ⟨u,hu,hr⟩ := hr
  have he (i) := (ZMod.intCast_eq_intCast_iff (f (reduce a u) i) (u i) a).mp
    (congrFun (h.sectionOn _ hu) i)
  choose z hz using fun i => Int.modEq_iff_add_fac.mp (he i).symm
  refine ⟨z,reduce a u,hu,fun i => ?_⟩
  change |r i + a * (L:ℝ) * (z i : ℝ) - L * (f (reduce a u) i : ℝ)| ≤ _
  rw [hz]
  push_cast
  convert hr i using 2
  ring

/-- Two versions agree on periodic fields and the second version reads only
the given lift. -/
def Copy (L : ℕ) (X : Finset (Site a)) (f : Site a → Grid) (g g' : Sm → ℂ) : Prop :=
  (∀ ζ ∈ DCutoff.periodicSet ((a:ℝ)*L), g ζ = g' ζ) ∧
  Measurable[MeasurableSpace.comap (observe (liftedRegion L X f)) inferInstance] g'

theorem Lift.copy (h : Lift X f) {g : Sm → ℂ} (hg : g ∈ localRing L X) :
    ∃ g', Copy L X f g g' := by
  obtain ⟨G,hG,rfl⟩ := hg
  choose z hz using fun x : region L X => h.point x.property
  let p : region L X → liftedRegion L X f := fun x => ⟨_,hz x⟩
  let H := fun u : liftedRegion L X f → ℝ => G (u ∘ p)
  have hm : Measurable H := hG.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  refine ⟨H ∘ observe (liftedRegion L X f),?_,hm.comp (Measurable.of_comap_le le_rfl)⟩
  intro ζ hζ
  change G (observe (region L X) ζ) = G (observe (liftedRegion L X f) ζ ∘ p)
  exact congrArg G (funext fun x => (hζ x.val (z x)).symm)

lemma Copy.mul {g g' k k' : Sm → ℂ} (hg : Copy L X f g g') (hk : Copy L X f k k') :
    Copy L X f (g*k) (g'*k') :=
  ⟨fun ζ hζ => congrArg₂ (· * ·) (hg.1 ζ hζ) (hk.1 ζ hζ),hg.2.mul hk.2⟩

lemma Copy.prod {ι : Type*} {g g' : ι → Sm → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Copy L X f (g i) (g' i)) :
    Copy L X f (∏ i ∈ s, g i) (∏ i ∈ s, g' i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact ⟨fun _ _ => rfl,measurable_const⟩
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih (fun _ hx => h _ (mem_insert_of_mem hx)))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {γ : Measure Sm}

theorem Lift.average (h : Lift X f) (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ)
    {g g' : Sm → ℂ} (hc : Copy P.L X f g g') :
    (∫ ζ, g ζ ∂γ) = ∫ ζ, g' ζ ∂A.J.M.P := by
  refine Eq.trans (integral_congr_ae ?_) (h.integral A ha hg hc.2)
  filter_upwards [hg.2.2.2.2] with ζ hζ
  apply hc.1
  rwa [← side_shell (L := P.L) ha]

end
end ConformalPhi4.Volume
