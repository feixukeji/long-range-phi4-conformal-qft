import ConformalPhi4.WardBarePair
import ConformalPhi4.WardBareEven

/-! Uniform two-point trajectories on the support of the covariance
variation. Both point evaluations use the same bare potential. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)

lemma near_sites (P : Plan N) (z t : R3) (hd : ‖z-t‖ < 1) :
    Tch P.L (Blk.mk 0 (nearest z)) (Blk.mk 0 (nearest t)) := by
  refine (tch_same P.odd.pos 0 _ _).mpr fun a => ?_
  have h₁ := abs_le.mp (nearest_bound z a)
  have h₂ := abs_le.mp (nearest_bound t a)
  have h₃ : |z a - t a| < 1 := (PiLp.norm_apply_le (z-t) a).trans_lt hd
  have h₄ : |((nearest z a:ℤ):ℝ) - nearest t a| < 2 := by
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp h₃]
  have h₅ : |nearest z a - nearest t a| < 2 := by exact_mod_cast h₄
  omega

def partner (L n : ℕ) (x t : R3) : Blk := ⟨0,nearest ((L:ℝ)^n • x-t)⟩

def pairBare (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x t : R3) :=
  let z := (P.L:ℝ)^n • x
  twoData A g m (bareAnchor P.L n x) (partner P.L n x t) z.ofLp (z-t).ofLp

def pairPoint (A : D.Dynamics P ε) (g m : ℝ) (r : ℕ) (f : Test) (t : R3) (n l : ℕ) (x : R3) :=
  insertionValue A g m n l r f (pairBare A g m n x t)

lemma near_partner (P : Plan N) (n : ℕ) (x t : R3) (ht : ‖t‖ < 1) :
    Tch P.L (bareAnchor P.L n x) (partner P.L n x t) :=
  near_sites P ((P.L:ℝ)^n • x) ((P.L:ℝ)^n • x-t) (by rwa [sub_sub_cancel])

lemma partner_cube (P : Plan N) (n : ℕ) (x t : R3) :
    ((P.L:ℝ)^n • x-t).ofLp ∈ cube (partner P.L n x t).pos :=
  mem_cube.mpr fun i => nearest_bound ((P.L:ℝ)^n • x-t) i

include F in
theorem pair_bare_input (n : ℕ) (x t : R3) (ht : ‖t‖ < 1) :
    ∃ v : RealAt A (bareAnchor P.L n x), v.val.val = pairBare A g m n x t ∧
      Parity A (PairPlan.sign false) v.val.val ∧ Spare v.val (twoPrice A g m) :=
  F.two_input rfl rfl (near_partner P n x t ht) (bare_cube P.L n x) (partner_cube P n x t)

include G in
theorem Context.pair_runs (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (t : R3) (ht : ‖t‖ < 1) :
    Abstract.Runs P.L (scalingDimension ε) false (fun i => rawRate C ^ i)
      (pairPoint A g m r f t) :=
  G.raw_runs hf hr (twoPrice_nn A g m) (fun n x => F.pair_bare_input n x t ht)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
