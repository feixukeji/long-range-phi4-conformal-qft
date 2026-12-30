import ConformalPhi4.WardBlockIterate
import ConformalPhi4.WardBlockWindows

/-! Replacement of the linearized activity on winding sets. Work with
the real derivative of the normalized source partition at finite period.
The size threshold is only on the direction, which can be rescaled. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open Dichotomy
variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)
  {k : ℕ} {x : A.Tangent} {u v : Volume.Sequence}

def rootedDerivative (A : D.Dynamics P ε) (g m : ℝ) (hf : HasCompactSupport f)
    (k i l : ℕ) (w : RootChange A g m k) (s : Finset Volume.Grid) (q : ℕ) :=
  deriv (fun t => ∑ z ∈ s, rootLog A g m hf k i l w z q t) 0

theorem WardCase.rooted_limit (k i l : ℕ) (w : RootChange A g m k) (s : Finset Volume.Grid) :
    Tendsto (rootedDerivative A g m hf k i l w s) atTop
      (𝓝 (∑ z ∈ s, d.rootForm hf k i l z w.mark)) := by
  have h := (eventually_all_finset s).mpr (fun z _ => d.root_log hf k i l w z)
  refine (tendsto_finsetSum s (fun z _ => d.periodic_limit hf k i l w z)).congr' ?_
  filter_upwards [h] with q hq
  exact (HasDerivAt.fun_sum hq).deriv.symm

theorem WardCase.rooted_sum (k i l : ℕ) (w : RootChange A g m k) :
    Tendsto (fun s => limUnder atTop (rootedDerivative A g m hf k i l w s))
      atTop (𝓝 (d.freeSum hf k i l w.mark)) :=
  (d.root_summable hf k i l w.mark).hasSum.congr fun s =>
    (d.rooted_limit hf k i l w s).limUnder_eq.symm

def WardCase.physicalRoot (d : WardCase F U ν) (hf : HasCompactSupport f)
    (k i l : ℕ) (x : A.Tangent) (hx : ‖x‖ ≤ 1/10)
    (u : Volume.Sequence) (hu : DerivativeLift A g m k x u) :=
  rootedDerivative A g m hf k i l (physicalChange F d.ready.1.toRoom k x hx u hu)

theorem WardCase.change_lift (i l : ℕ) (hx : ‖x‖ ≤ 1/10)
    (hu : DerivativeLift A g m k x u) (hv : DerivativeLift A g m k x v)
    (s : Finset Volume.Grid) :
    Tendsto (fun q => d.physicalRoot hf k i l x hx u hu s q -
      d.physicalRoot hf k i l x hx v hv s q) atTop (𝓝 0) := by
  have ht := (d.rooted_limit hf k i l (physicalChange F d.ready.1.toRoom k x hx u hu) s).sub
    (d.rooted_limit hf k i l (physicalChange F d.ready.1.toRoom k x hx v hv) s)
  simp only [physicalChange,sub_self] at ht
  exact ht

/-- Values on the winding sets may be changed freely within a uniform
root bound, including after summing over any fixed observation window. -/
theorem WardCase.winding_zero (i l : ℕ) (hx : ‖x‖ ≤ 1/10)
    (hu : DerivativeLift A g m k x u)
    (hb : ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], NormBound A P.κ (v a) b)
    (he : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ Y, ¬Winding Y →
      ∀ φ ∈ periodicSet a, v a Y φ = u a Y φ) (s : Finset Volume.Grid) :
    ∃ hv : DerivativeLift A g m k x v,
    Tendsto (fun q => d.physicalRoot hf k i l x hx u hu s q -
      d.physicalRoot hf k i l x hx v hv s q) atTop (𝓝 0) := by
  have hv : DerivativeLift A g m k x v := by
    refine ⟨fun X hX => ?_,hb⟩
    filter_upwards [hu.1 X hX,he,eventually_gt_atTop X.card] with a h h' ha _ φ hp
    obtain ⟨p,hp',_⟩ := lift_short (lt_of_le_of_lt (project_card_le a X) ha)
    exact (h' (Volume.project a X) (not_not.mpr ⟨p,hp'⟩) φ hp).trans (h φ hp)
  exact ⟨hv,d.change_lift hf i l hx hu hv s⟩

def velocityLift (F : Dynamics.Frame A g m C B) (k : ℕ) (c : ℝ) : Volume.Sequence :=
  fun a _ => orbitLift A g m k (c • initialTangent F.critical F.small) a

omit [NeZero P.L] in
theorem velocity_lift (F : Dynamics.Frame A g m C B) (k : ℕ) {c : ℝ}
    (hc : ‖c • F.velocity k‖ ≤ 1/10) :
    DerivativeLift A g m k (c • F.velocity k) (velocityLift F k c) := by
  rw [velocity_eq] at hc ⊢
  rw [← map_smul] at hc ⊢
  exact orbit_lift F k _ hc

omit [NeZero P.L] in
lemma common_scale (F : Dynamics.Frame A g m C B) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ‖c • F.velocity k‖ ≤ 1/10 ∧ ‖c • F.velocity (k+1)‖ ≤ 1/10 := by
  let t := ‖F.velocity k‖ + ‖F.velocity (k+1)‖ + 1
  have ht : 0 < t := by unfold t; positivity
  let c := (10*t)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have h (v : A.Tangent) (hv : ‖v‖ ≤ t) : ‖c • v‖ ≤ 1/10 := by
    erw [norm_smul,Real.norm_of_nonneg hc.le]
    refine (mul_le_mul_of_nonneg_left hv hc.le).trans_eq ?_
    unfold c; field_simp
  exact ⟨c,hc,h _ (by unfold t; linarith [norm_nonneg (F.velocity (k+1))]),
    h _ (by unfold t; linarith [norm_nonneg (F.velocity k)])⟩

theorem WardCase.physical_sum (k i l : ℕ) {c : ℝ} (hc : ‖c • F.velocity k‖ ≤ 1/10)
    (hu : DerivativeLift A g m k (c • F.velocity k) u) :
    Tendsto (fun s => limUnder atTop (d.physicalRoot hf k i l _ hc u hu s)) atTop
      (𝓝 (c * d.bulkAt hf k i l)) := by
  have ht := d.rooted_sum hf k i l (physicalChange F d.ready.1.toRoom k _ hc u hu)
  have he : (physicalChange F d.ready.1.toRoom k _ hc u hu).mark =
      c • F.markMap k (F.velocity k) := map_smul (F.markMap k) c _
  rw [he,map_smul,smul_eq_mul] at ht
  exact ht

end
end ConformalPhi4.Limit
