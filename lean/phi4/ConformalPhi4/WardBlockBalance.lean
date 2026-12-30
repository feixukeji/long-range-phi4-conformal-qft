import ConformalPhi4.WardBlockExtraction

/-! Finite one-shell identity with both tangent representatives.
The activity on the right is the actual coefficient derivative,
including the derivative of every winding term. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp

private def SameJet (f g : ℝ → ℂ) :=
  f 0 = g 0 ∧ ∃ b, HasDerivAt f b 0 ∧ HasDerivAt g b 0

namespace SameJet
variable {f g u v : ℝ → ℂ}

private lemma fixed (a : ℂ) : SameJet (fun _ => a) (fun _ => a) :=
  ⟨rfl,0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

private lemma mul (h : SameJet f g) (k : SameJet u v) :
    SameJet (fun t => f t*u t) (fun t => g t*v t) := by
  obtain ⟨he,b,hf,hg⟩ := h
  obtain ⟨he',a,hu,hv⟩ := k
  refine ⟨congrArg₂ (· * ·) he he',_,hf.mul hu,?_⟩
  rw [he,he']; exact hg.mul hv

private lemma prod {ι : Type} (S : Finset ι) {f g : ℝ → ι → ℂ}
    (h : ∀ i, SameJet (fun t => f t i) (fun t => g t i)) :
    SameJet (fun t => ∏ i ∈ S, f t i) (fun t => ∏ i ∈ S, g t i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using fixed 1
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

private lemma gas {ι : Type} (T : ι → ι → Prop) (S : Finset ι)
    {f g : ℝ → ι → ℂ} {u v : ℝ → Finset ι → ℂ}
    (h : ∀ i, SameJet (fun t => f t i) (fun t => g t i))
    (k : ∀ Y, SameJet (fun t => u t Y) (fun t => v t Y)) :
    SameJet (fun t => gasOn T S (f t) (u t)) (fun t => gasOn T S (g t) (v t)) := by
  have hh (A : Finset (Finset ι)) := (prod (S \ U A) h).mul (prod A k)
  choose b hb using fun A => (hh A).2
  exact ⟨sum_congr rfl fun A _ => (hh A).1,∑ A ∈ fams T S, b A,
    HasDerivAt.fun_sum fun A _ => (hb A).1,HasDerivAt.fun_sum fun A _ => (hb A).2⟩

end SameJet

set_option maxHeartbeats 500000
set_option maxRecDepth 2500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] [NeZero P.L]
local instance (priority := high) balanceSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {x : A.Tangent} {φ : Sm} (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
  (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a) (room : Room A)

def stateCell (A : D.Dynamics P ε) (p : A.S.rg.Point) (φ : Sm) (i : Site a) :=
  cellFactor (A.S.rg.input p).g (A.S.rg.input p).m (Frame.variance₀ A)
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {sectionCell i} φ)

include hφ in
omit [NeZero P.L] in
lemma stateSite_eq (A : D.Dynamics P ε) (p : A.S.rg.Point) (i : Site a) :
    stateSite a A p φ i = stateCell A p φ i := by
  have h := bare_potential A.S.rg.hσ (NeZero.pos a) hφ (A.S.rg.gbar+p.1) p.2.1
    (D.P (scalingDimension ε) 0 1 0) (sectionCell i)
  rw [show reduce a (sectionCell i).pos = i from section_residue i,state_g A p,← wick_eq A] at h
  rw [stateSite,← wick_eq A]
  exact h

omit [NeZero P.L] in
lemma stateCell_line (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (φ : Sm) (i : Site a) (t : ℝ) :
    stateCell A (layerPath A g m k x t) φ i = torusCells A g m k x φ a t i := by
  unfold stateCell
  rw [← disk_real]; rfl

include hc hφ in
omit [NeZero P.L] in
private lemma cell_jet (k : ℕ) (x : A.Tangent) (i : Site a) :
    SameJet (fun t => stateSite a A (A.J.flow.f (layerPath A g m k x t)) φ i)
      (fun t => torusCells A g m (k+1) (hc.tangent k x) φ a t i) := by
  let y := hc.tangent k x
  have he : A.J.flow.f (A.path g m k) = A.path g m (k+1) := (Function.iterate_succ_apply' ..).symm
  have h₀ : HasDerivAt (fun t => torusCells A g m (k+1) y φ a t i)
      (cellVelocity A g m (k+1) φ y (sectionCell i)) (↑(0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact varied_cell_deriv .. 
  refine ⟨?_,_,?_,h₀.comp_ofReal⟩
  · simp only [layerPath_zero,he,Complex.ofReal_zero,torusCells_zero A g m (k+1) y φ hφ,y]; rfl
  have hd : RG.DAt (RG.increment A.J (A.path g m k)) (hc.variation k).map :=
    (hc.derivative k).sub_const _
  let G (v) := stateCell A (A.S.rg.vary (A.path g m (k+1)) v) φ i
  have hg : NormDiff G := by
    have h (v) : G v = variedCell A g m (k+1) φ v 1 (sectionCell i) := by
      have e := stateCell_line A g m (k+1) v φ i 1
      rw [layerPath,one_smul,Complex.ofReal_one] at e
      exact e
    rw [funext h]
    exact cell_smooth A g m (k+1) φ (sectionCell i)
  have ht : HasDerivAt (fun t : ℝ => G (t • y))
      (cellVelocity A g m (k+1) φ y (sectionCell i)) 0 :=
    h₀.comp_ofReal.congr_of_eventuallyEq
      (Eventually.of_forall fun t => stateCell_line A g m (k+1) y φ i t)
  refine (pullback_line hd (RG.increment_zero _ _) x hg ht).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun t => ?_
  dsimp only [G]
  rw [stateSite_eq hφ,layerPath,← RG.step_increment,he]

include hc hx ha hφ room in
theorem output_derivative (k : ℕ) :
    HasDerivAt (updatedDensity A g m k x a φ)
      (torusSum A g m (k+1) (hc.tangent k x) (updatedVelocity A g m k x) φ a) 0 := by
  let w := updatedVelocity A g m k x
  have hK (Y : Finset (Site a)) :
      SameJet (fun t => updateAt A g m k x t a Y φ)
        (fun t => torusActivities A g m (k+1) w φ a t Y) := by
    refine ⟨?_,w a Y φ,(update_diff hc hx ha hφ room k Y).hasDerivAt,?_⟩
    · dsimp only; rw [updateAt_zero,torusActivities,Complex.ofReal_zero,zero_smul,add_zero]; rfl
    have h : HasDerivAt (fun t => torusActivities A g m (k+1) w φ a t Y)
        (w a Y φ) (↑(0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero]
      simpa only [torusActivities,atField,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using!
        (((hasDerivAt_id' (0:ℂ)).mul_const (w a Y φ)).const_add (torusK A g m (k+1) a Y φ))
    exact h.comp_ofReal
  have h := SameJet.gas Adj univ (f := fun t => stateSite a A (A.J.flow.f (layerPath A g m k x t)) φ)
    (g := fun t => torusCells A g m (k+1) (hc.tangent k x) φ a t)
    (u := fun t => atField (updateAt A g m k x t a) φ)
    (v := fun t => torusActivities A g m (k+1) w φ a t) (cell_jet hc hφ k x) hK
  obtain ⟨b,h₁,h₂⟩ := h.2
  have ht : HasDerivAt (variedTorus A g m (k+1) (hc.tangent k x) w φ a)
      (torusSum A g m (k+1) (hc.tangent k x) w φ a) (↑(0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact torus_deriv A _ _ _ _ _ _ hφ
  exact h₁.congr_deriv (h₂.unique ht.comp_ofReal)

variable (F : Dynamics.Frame A g m C B) (rt : TerminalRoom A) (hm : MarkRoom A)
  (hε : P.A*ε ≤ P.cL)
include F ha hx hφ hm hε in
theorem torus_balance (k : ℕ) :
    shellMarks A g m k x a φ =
      torusSum A g m (k+1) (F.critical.tangent k x) (updatedVelocity A g m k x) φ a +
        vacuumVelocity A g m k x a * density₀ a A g m (k+1) φ := by
  exact sub_eq_iff_eq_add.mp ((outgoing_derivative hx ha hφ F hm hε k).unique
    (output_derivative F.critical hx ha hφ hm.toRoom k))

include F ha hx hφ hm hε rt in
theorem torus_balance_normalized (k : ℕ) :
    (∑ i : Site (a*P.L), normalizedMark A g m (k+1) a φ
      (torusOne a A g m k 0 (inputMark A g m k x i))) =
    ∑ j : Site a, normalizedMark A g m (k+1) a φ (torusDerivative A g m (k+1)
      (sectionCell j) (F.critical.tangent k x) (updatedVelocity A g m k x) a) :=
  finite_balance hx ha hφ F hm rt hε k
    (fun _ h => output_derivative F.critical hx ha h hm.toRoom k)

end
end ConformalPhi4.Volume
