import ConformalPhi4.WardBlockHolomorphic

/-! The derivative computed by the complex disk agrees with the local representative. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) holomorphicSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (k : ℕ)

omit [NeZero a] [NeZero P.L] in
lemma extract_holomorphic {z : ℂ} {ι : Type*} (T : ι → ι → Prop) (Λ : Finset ι)
    (b : ℂ → ι → ℂ) (u : ℂ → Finset ι → ℂ) (p : ℂ → Finset ι → ι → ℂ)
    (S : Finset (Finset ι)) (Y : Finset ι)
    (hb : ∀ i, DifferentiableAt ℂ (fun t => b t i) z)
    (hu : ∀ X, DifferentiableAt ℂ (fun t => u t X) z)
    (hp : ∀ X i, DifferentiableAt ℂ (fun t => p t X i) z)
    (hn : ∀ X i, p z X i ≠ 0) :
    DifferentiableAt ℂ (fun t => extr T Λ (b t) (u t) (p t)
      (fun X i => (p t X i)⁻¹) S Y) z := by
  have h₁ (i) : DifferentiableAt ℂ (fun t => newW (b t) (p t) S i) z :=
    (hb i).mul (DifferentiableAt.fun_finsetProd fun _ _ => hp _ i)
  have h₂ (X : Finset ι) : DifferentiableAt ℂ (fun t => Kt T (b t) (u t) (p t) S X) z := by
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


local notation "dsAt" => fun t => discSlice a A g m k x t φ
local notation "inputAt" => fun t => inNoise (L := P.L) ε φ (diskPatch A g m k x t (a*P.L))

include hc hx ha hφ room in
theorem diskOutput_holomorphic (Y : Finset (Site a)) (hw : z ∈ Metric.closedBall (0:ℂ) 1) :
    DifferentiableAt ℂ (fun t => diskOutput a A g m k x t Y φ) z := by
  let s := dsAt
  have h₀ (W i) : Differentiable ℂ (fun t => (s t).F₀ W i) :=
    counter_zero_entire hc k hx (lifted 1 (rep i) W) (block 1 (rep i))
  have h₁ (W i) : Differentiable ℂ (fun t => (s t).F₁ W i) :=
    counter_field_entire hc k hx (lifted 1 (rep i) W) (block 1 (rep i)) φ
  have hv (i) : Differentiable ℂ (fun t => (s t).vac i) :=
    Differentiable.fun_finsetProd fun W _ => (h₀ W i).cexp
  have hg (i) : Differentiable ℂ (fun t => (s t).grouped i) :=
    Differentiable.fun_finsetProd fun l _ => diskBase_entire A g m k x (down P.L ε φ) l
  have hf (W i) : Differentiable ℂ (fun t => (s t).factor W i) :=
    ((h₀ W i).add (h₁ W i)).cexp
  unfold diskOutput Slice.output
  refine DifferentiableAt.mul ?_ ?_
  · exact (DifferentiableAt.fun_finsetProd fun i _ => hv i z).inv
      (prod_ne_zero_iff.mpr fun i _ => (s z).vac_ne i)
  exact extract_holomorphic Adj univ (fun t => (s t).grouped)
    (fun t => (s t).integrated (lawAt A a) ((inputAt) t))
    (fun t => (s t).factor) (small a) Y (fun i => hg i z)
      (fun V => fluctuation_holomorphic hc hx ha hφ room k V hw) (fun W i => hf W i z)
      (fun _ _ => Complex.exp_ne_zero _)

open Reblock
include ha hφ in
lemma diskOutput_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (Y : Finset (Site a)) (t : ℝ) :
    diskOutput a A g m k x t Y φ = updateAt A g m k x t a Y φ := by
  let s := discSlice a A g m k x t φ
  let p := layerPath A g m k x t
  let s' := stateSlice a A p φ
  let K := inNoise (L := P.L) ε φ (patchedK A g m k p (a*P.L))
  have hv : s.v = s'.v := funext fun i => diskBase_real hφ A g m k x i t
  have hp : s.integrated (lawAt A a) K = s'.integrated (lawAt A a) K := by
    funext X
    unfold Slice.integrated 𝒮 Extraction.act
    rw [hv]
    refine sum_congr rfl fun C _ => ?_
    unfold wgt
    split
    swap
    · rfl
    refine congrArg (· * _) (integral_congr_ae ?_)
    filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
    rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
    simp only [Pi.mul_apply,Finset.prod_apply]
    exact congrArg (_ * ·) (prod_congr rfl fun i _ => diskP_real hφ A g m k x i hζ t)
  have h₀ : s.F₀ = s'.F₀ := by dsimp only [s,s',discSlice,stateSlice,Slice.initial,p]; rw [disk_real]; rfl
  have h₁ : s.F₁ = s'.F₁ := by dsimp only [s,s',discSlice,stateSlice,Slice.initial,p]; rw [disk_real]; rfl
  rw [diskOutput,diskPatch_real,updateAt,patchedOutput]
  change s.output (lawAt A a) K Y = s'.output (lawAt A a) K Y
  rw [Slice.output,Slice.output,hp]
  unfold Slice.factor Slice.grouped Slice.vac
  rw [h₀,h₁,hv]

include hc hx ha hφ room in
theorem diskOutput_derivative (Y : Finset (Site a)) :
    localVelocity A g m k x a Y φ =
      deriv (fun t => diskOutput a A g m k x t Y φ) 0 := by
  rw [localVelocity_eq hc hx ha hφ room]
  have h := diskOutput_holomorphic hc hx ha hφ room k Y
    (show (0:ℂ) ∈ Metric.closedBall 0 1 by simp)
  have h' : HasDerivAt (fun t => diskOutput a A g m k x t Y φ)
      (deriv (fun t => diskOutput a A g m k x t Y φ) 0) (↑(0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact h.hasDerivAt
  exact (h'.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (diskOutput_real ha hφ A g m k x Y t).symm)).deriv

end
end ConformalPhi4.Volume
