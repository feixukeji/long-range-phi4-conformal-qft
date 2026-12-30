import ConformalPhi4.WardBlockWinding

/-! The comparison at a fixed boundary between k and k+1. The lifts
at both levels can be chosen separately, including lifts with winding
terms. They act by changing the uncovered weights and activities. -/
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

variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)
  {k : ℕ} {c : ℝ} {u v : Volume.Sequence}

theorem WardCase.paired_limit (i l : ℕ)
    (h : ‖c • F.velocity k‖ ≤ 1/10) (h' : ‖c • F.velocity (k+1)‖ ≤ 1/10)
    (hu : DerivativeLift A g m k (c • F.velocity k) u)
    (hv : DerivativeLift A g m (k+1) (c • F.velocity (k+1)) v) :
    Tendsto (fun r => limUnder atTop fun q =>
      d.physicalRoot hf k (i+1) l _ h u hu (box 0 (fineRadius P.L r)) q -
      d.physicalRoot hf (k+1) i l _ h' v hv (box 0 r) q) atTop
        (𝓝 (c*(d.bulkAt hf k (i+1) l - d.bulkAt hf (k+1) i l))) := by
  have h₁ := (d.physical_sum hf k (i+1) l h hu).comp (grid_exhaustion.comp (fine_radius_limit P))
  have h₂ := (d.physical_sum hf (k+1) i l h' hv).comp grid_exhaustion
  rw [mul_sub]
  refine (h₁.sub h₂).congr fun r => ?_
  have t₁ := d.rooted_limit hf k (i+1) l (physicalChange F d.ready.1.toRoom k _ h u hu)
    (box 0 (fineRadius P.L r))
  have t₂ := d.rooted_limit hf (k+1) i l (physicalChange F d.ready.1.toRoom (k+1) _ h' v hv)
    (box 0 r)
  simp only [Function.comp_apply,physicalRoot,t₁.limUnder_eq,t₂.limUnder_eq]
  exact (t₁.sub t₂).limUnder_eq.symm

omit [NeZero P.L] in
/-- No norm assumption on the two velocities is necessary. The same
positive scalar rescales the tangent before and after the shell. -/
theorem WardCase.orbit_changes (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ‖c • F.velocity k‖ ≤ 1/10 ∧ ‖c • F.velocity (k+1)‖ ≤ 1/10 ∧
      DerivativeLift A g m k (c • F.velocity k) (velocityLift F k c) ∧
      DerivativeLift A g m (k+1) (c • F.velocity (k+1)) (velocityLift F (k+1) c) := by
  obtain ⟨c,hc,h,h'⟩ := common_scale F k
  exact ⟨c,hc,h,h',velocity_lift F k h,velocity_lift F (k+1) h'⟩

theorem WardCase.bulkAt_of_paired (i l : ℕ) (hc : 0 < c)
    (h : ‖c • F.velocity k‖ ≤ 1/10) (h' : ‖c • F.velocity (k+1)‖ ≤ 1/10)
    (hu : DerivativeLift A g m k (c • F.velocity k) u)
    (hv : DerivativeLift A g m (k+1) (c • F.velocity (k+1)) v)
    (bound : ∀ δ > (0:ℝ), ∀ᶠ r in atTop, ∀ᶠ q in atTop,
      |d.physicalRoot hf k (i+1) l _ h u hu (box 0 (fineRadius P.L r)) q -
        d.physicalRoot hf (k+1) i l _ h' v hv (box 0 r) q| ≤ δ) :
    d.bulkAt hf k (i+1) l = d.bulkAt hf (k+1) i l := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc.ne'
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
  rw [zero_add]
  refine le_of_tendsto (d.paired_limit hf i l h h' hu hv).abs ?_
  filter_upwards [bound δ hδ] with r hr
  have t₁ := d.rooted_limit hf k (i+1) l (physicalChange F d.ready.1.toRoom k _ h u hu)
    (box 0 (fineRadius P.L r))
  have t₂ := d.rooted_limit hf (k+1) i l (physicalChange F d.ready.1.toRoom (k+1) _ h' v hv)
    (box 0 r)
  have ht := t₁.sub t₂
  exact ht.limUnder_eq.symm ▸ le_of_tendsto ht.abs hr

end
end ConformalPhi4.Limit
