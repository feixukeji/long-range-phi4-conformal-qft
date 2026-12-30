import ConformalPhi4.WardBlockPeriodicGas

/-! Identify the activity part of the periodic derivative on fixed
polymers. This works for the actual nonlinear iterate of the bare data. -/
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
local instance (priority := high) iterVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

open Dichotomy

def stateActivity (A : D.Dynamics P ε) (X : Finset Blk) (φ : Sm) (p : A.S.rg.Point) :=
  evaluated A φ (stepInputK P.L 0 (A.J.D.C:E3 → ℝ) (A.S.rg.input p)) X

lemma activity_line (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent)
    (t : ℝ) (X : Finset Blk) :
    stateActivity A X φ (A.S.rg.vary (A.path g m n) (t • x)) =
      variedActivity A g m n φ x t X := by
  let s := A.S.rg
  have hk : (s.line (A.path g m n) (s.physical x) t).w = (A.input g m n).w := by
    rw [RG.line_real]
    change toWeighted ((A.path g m n).2.2.2 + 0).val = _
    rw [add_zero]; rfl
  unfold stateActivity RG.vary
  rw [← RG.line_real]
  dsimp only [s] at hk
  rw [evaluated,stepInputK,hk]
  rfl

lemma activity_one (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent)
    (X : Finset Blk) :
    stateActivity A X φ (A.S.rg.vary (A.path g m n) x) =
      variedActivity A g m n φ x 1 X := by
  have h := activity_line A g m n φ x 1 X
  erw [Complex.ofReal_one,one_smul] at h
  exact h

def orbitActivity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (X : Finset Blk) (φ : Sm) (t : ℝ) :=
  stateActivity A X φ (A.J.flow.f^[k] (A.S.rg.vary (A.start g m) (t • x)))

theorem orbit_derivative (hc : A.Critical g m) (hx : Level X) (k : ℕ) (φ : Sm) (x : A.Tangent) :
    HasDerivAt (orbitActivity A g m k x X φ)
      (evalData A (dotK A g m k (it hc.tangent k x)) X φ) 0 := by
  obtain ⟨d,hd,he⟩ := hc.tangent_iterate k
  let y := it hc.tangent k x
  let v := evalData A (dotK A g m k y) X φ
  have h₀ : HasDerivAt (fun t => variedActivity A g m k φ y t X) v ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hc.varied_activity_deriv k φ y hx
  let G (w) := variedActivity A g m k φ w 1 X
  have hl : HasDerivAt (fun t : ℝ => G (t • y)) v 0 := by
    refine h₀.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (activity_one A g m k φ _ X).symm.trans (activity_line A g m k φ _ t X)
  have hdx : d x = y := DFunLike.congr_fun he x
  have h₂ := pullback_line hd (RG.response_zero _ _ k) x (activity_smooth A g m k φ X)
    (c := v) (by rw [hdx]; exact hl)
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (congrArg (stateActivity A X φ) (RG.response_exact A.J (A.start g m) k (t • x)).symm).trans
    (activity_one A g m k φ _ X)

def orbitLift (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) (Y : Finset (Site a)) (φ : Sm) :=
  if Y ⊆ chart a (a/3) then
    deriv (orbitActivity A g m k x (Y.image (block 0 ∘ unchart a (a/3))) φ) 0
  else 0

theorem orbitLift_eq (hc : A.Critical g m) (k : ℕ) (x : A.Tangent) (a : ℕ) [NeZero a] :
    orbitLift A g m k x a = chartVelocity A g m k (it hc.tangent k x) a := by
  funext Y φ
  rw [orbitLift,chartVelocity,chartField]
  split
  · apply HasDerivAt.deriv
    apply orbit_derivative hc
    intro y hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hy
    rfl
  rfl

theorem orbit_lift (F : Dynamics.Frame A g m C B) (k : ℕ) (x : A.Tangent)
    (hx : ‖it F.critical.tangent k x‖ ≤ 1/10) :
    DerivativeLift A g m k (it F.critical.tangent k x) (fun a _ => orbitLift A g m k x a) := by
  have hh : (fun a _ => orbitLift A g m k x a : Sequence) =
      chartVelocity A g m k (it F.critical.tangent k x) := by
    funext a _
    exact orbitLift_eq F.critical k x a
  rw [hh]
  exact chartVelocity_lift F hx k

end
end ConformalPhi4.Volume
