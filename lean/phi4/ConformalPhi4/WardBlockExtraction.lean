import ConformalPhi4.WardBlockFluctuation

/-! Differentiating all output coefficients, including the winding
ones, at any fixed period. -/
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
local instance (priority := high) extrVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (room : Room A) (k : ℕ)
local notation "sliceAt" => fun t : ℝ => stateSlice a A (layerPath A g m k x t) φ

omit [NeZero P.L] [NeZero a] in
lemma extract_diff {ι : Type*} (T : ι → ι → Prop) (Λ : Finset ι)
    (b : ℝ → ι → ℂ) (u : ℝ → Finset ι → ℂ) (p : ℝ → Finset ι → ι → ℂ)
    (S : Finset (Finset ι)) (Y : Finset ι)
    (hb : ∀ i, DifferentiableAt ℝ (fun t => b t i) 0)
    (hu : ∀ X, DifferentiableAt ℝ (fun t => u t X) 0)
    (hp : ∀ X i, DifferentiableAt ℝ (fun t => p t X i) 0)
    (hn : ∀ X i, p 0 X i ≠ 0) :
    DifferentiableAt ℝ (fun t => extr T Λ (b t) (u t) (p t)
      (fun X i => (p t X i)⁻¹) S Y) 0 := by
  have h₁ (i) : DifferentiableAt ℝ (fun t => newW (b t) (p t) S i) 0 :=
    (hb i).mul (DifferentiableAt.fun_finsetProd fun _ _ => hp _ i)
  have h₂ (X : Finset ι) : DifferentiableAt ℝ (fun t => Kt T (b t) (u t) (p t) S X) 0 := by
    unfold Kt Jp Extraction.act Extraction.wt
    refine (hu X).sub ((DifferentiableAt.fun_finsetProd fun i _ => hb i).mul ?_)
    refine DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.fun_finsetProd fun W _ => ?_
    exact (DifferentiableAt.fun_finsetProd fun i _ => hp W i).sub_const _
  unfold extr Extraction.act
  refine DifferentiableAt.fun_sum fun C _ => ?_
  unfold Extraction.term
  by_cases h : Valid T C
  swap
  · simp only [if_neg h]; exact differentiableAt_const _
  simp only [if_pos h]
  refine ((DifferentiableAt.fun_finsetProd fun i _ => h₁ i).mul
    (DifferentiableAt.fun_finsetProd fun X _ => h₂ X)).mul
      (DifferentiableAt.fun_finsetProd fun W _ => ?_)
  exact (DifferentiableAt.fun_finsetProd fun i _ => (hp W i).inv (hn W i)).sub_const _

include hc hx in
omit [NeZero P.L] [NeZero a] in
lemma vacuumFactor_diff (φ : Sm) (W : Finset (Site a)) (i : Site a) :
    Differentiable ℝ (fun t => (stateSlice a A (layerPath A g m k x t) φ).F₀ W i) := by
  have h := (counter_zero_entire hc k hx (lifted 1 (rep i) W) (block 1 (rep i))).restrictScalars ℝ
  have ht := h.comp Complex.ofRealCLM.differentiable
  simp only [Function.comp_def,Complex.ofRealCLM_apply,disk_real] at ht
  exact ht

include hc hx in
omit [NeZero P.L] [NeZero a] in
lemma fieldFactor_diff (φ : Sm) (W : Finset (Site a)) (i : Site a) :
    Differentiable ℝ (fun t => (stateSlice a A (layerPath A g m k x t) φ).F₁ W i) := by
  have h := (counter_field_entire hc k hx (lifted 1 (rep i) W) (block 1 (rep i)) φ).restrictScalars ℝ
  have ht := h.comp Complex.ofRealCLM.differentiable
  simp only [Function.comp_def,Complex.ofRealCLM_apply,disk_real] at ht
  exact ht

include hc hx ha hφ room in
theorem update_diff (Y : Finset (Site a)) :
    DifferentiableAt ℝ (fun t => updateAt A g m k x t a Y φ) 0 := by
  let s := sliceAt
  have hv (i) : Differentiable ℝ (fun t => (s t).vac i) :=
    Differentiable.fun_finsetProd fun W _ => (vacuumFactor_diff hc hx k φ W i).cexp
  have hg (i) : Differentiable ℝ (fun t => (s t).grouped i) :=
    Differentiable.fun_finsetProd fun l _ => base_diff hφ A g m k x l
  have hf (W i) : Differentiable ℝ (fun t => (s t).factor W i) :=
    ((vacuumFactor_diff hc hx k φ W i).add (fieldFactor_diff hc hx k φ W i)).cexp
  unfold updateAt patchedOutput Slice.output
  refine DifferentiableAt.mul ?_ ?_
  · exact (DifferentiableAt.fun_finsetProd fun i _ => hv i 0).inv
      (prod_ne_zero_iff.mpr fun i _ => (s 0).vac_ne i)
  exact extract_diff Adj univ (fun t => (s t).grouped)
    (fun t => (s t).integrated (lawAt A a) (inNoise (L := P.L) ε φ
      (patchedK A g m k (layerPath A g m k x t) (a*P.L))))
    (fun t => (s t).factor) (small a) Y (fun i => hg i 0)
      (fluctuation_diff hc hx ha hφ room k) (fun W i => hf W i 0)
      (fun _ _ => Complex.exp_ne_zero _)

end
end ConformalPhi4.Volume
