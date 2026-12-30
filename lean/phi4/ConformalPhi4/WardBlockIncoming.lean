import ConformalPhi4.WardBlockShell

/-! Sum the differentiated torus marks through the first shell. The
common vacuum is kept explicitly and the last field is arbitrary. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) inVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (F : Dynamics.Frame A g m C B) (room : MarkRoom A) (hε : P.A*ε ≤ P.cL)

def inputMark (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (i : Site a) :=
  torusDerivative A g m k (sectionCell i) x (chartVelocity A g m k x) a

include F ha hx room in
lemma input_mark_control (k : ℕ) (i : Site a) :
    Controlled (2*P.κ) (inputMark A g m k x i) ∧
      Carries (inputMark A g m k x i) {sectionCell i} := by
  have h₁ := pinned_norm (F.critical.dotCell_good F.small hx k (y := sectionCell i) rfl)
    rfl F.critical room.toRoom ha k
  have h₂ := pinned_norm (good_empty A (sectionCell i)) rfl F.critical room.toRoom ha k
  have h₃ := chartField_bound (a := a) (r := a/3) (by omega) (F.critical.dotK_regular k x)
    (dotK_support A g m k x) _ (dotKPrice_pos A).le (F.critical.dotK_large F.small hx k)
  exact ⟨((h₁.minus h₂).plus (weightedRoot_bound h₃ (sectionCell i))).double.controlled,
    torusDerivative_carries A g m k (sectionCell i) x _⟩

def shellMarks (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (φ : Sm) :=
  ∑ i : Site (a*P.L), density₁ a A g m (k+1) 0
    (torusOne a A g m k 0 (inputMark A g m k x i)) φ

include F ha hx hφ room hε in
lemma integrate_mark (k : ℕ) (i : Site (a*P.L)) :
    let W := density₁ (a*P.L) A g m k 0 (inputMark A g m k x i)
    Integrable (fun ζ => W (down P.L ε φ + ζ)) (lawAt A a) ∧
    (∫ ζ, W (down P.L ε φ + ζ) ∂lawAt A a) =
      vacuum a A g m k * density₁ a A g m (k+1) 0
        (torusOne a A g m k 0 (inputMark A g m k x i)) φ := by
  intro W
  have hl := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  obtain ⟨hu,hw⟩ := input_mark_control (F := F) hx hl room k i
  have hj := located_zero {sectionCell i}
  have hs := hw.source P.odd hj
  have ht := hw _ (mem_singleton_self _)
  have hi := int₁ ha F.critical k room.triple hε hφ hu hj.1 hs ht
  have he := density₁_step ha F.critical k room.triple hε hφ hu hj.1 hs ht
  rw [next_zero,gain_zero,one_mul] at he
  unfold shellEval blend at hi
  unfold integrate blend at he
  rw [pow_one] at hi he
  exact ⟨hi,he⟩

include F ha hx hφ room hε in
theorem shell_marks_derivative (k : ℕ) :
    HasDerivAt (patchDensity A g m k x a φ)
      (vacuum a A g m k * shellMarks A g m k x a φ) 0 := by
  have hd := (shell_derivative F.critical hx ha hφ room hε k).2
  refine hd.congr_deriv ?_
  let f (i : Site (a*P.L)) := fun ζ =>
    density₁ (a*P.L) A g m k 0 (inputMark A g m k x i) (down P.L ε φ + ζ)
  have h (i) := integrate_mark (F := F) hx ha hφ room hε k i
  change (∫ ζ, ∑ i, f i ζ ∂lawAt A a) = _
  rw [integral_finsetSum _ (fun i _ => (h i).1),shellMarks,mul_sum]
  exact sum_congr rfl fun i _ => (h i).2

def evolvedDensity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (φ : Sm) (t : ℝ) :=
  patchDensity A g m k x a φ t / vacuum a A g m k

lemma evolvedDensity_zero (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (φ : Sm) :
    evolvedDensity A g m k x a φ 0 = density₀ a A g m (k+1) φ := by
  have hn : vacuum a A g m k ≠ 0 := Slice.total_ne _
  rw [evolvedDensity,patchDensity,layerPath_zero,stateDensity,output_start]
  have h : stateVac A a (A.path g m k) = vacuum a A g m k :=
    (stateVac_eq A a _ 0).symm.trans (vacuum_eq A g m k _)
  rw [h,mul_div_cancel_left₀ _ hn]
  have he : A.J.flow.f (A.path g m k) = A.path g m (k+1) := (Function.iterate_succ_apply' ..).symm
  rw [he]
  rfl

include F ha hx hφ room hε in
theorem evolvedDensity_derivative (k : ℕ) :
    HasDerivAt (evolvedDensity A g m k x a φ) (shellMarks A g m k x a φ) 0 := by
  have hn : vacuum a A g m k ≠ 0 := Slice.total_ne _
  refine ((shell_marks_derivative (F := F) hx ha hφ room hε k).div_const
    (vacuum a A g m k)).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hn]

end
end ConformalPhi4.Volume
