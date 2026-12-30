import ConformalPhi4.WardProbeChart

/-! On the three basic chart vectors the linear probes are exactly
the sampled observables, independently of the chosen source box. -/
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
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)
open Abstract (Sample Column)
variable (lin : LinearRead A g m) (law : ProbeLaw A g m) (p : Column)
    (b : TestBox f)

def sampledAt {ε a : ℝ} {p : Column} {z : ℕ → ℝ} (S : Sample p ε z a) (k : ℕ → ℕ) :
    Sample p ε (fun n => z (k n)) a where
  C := S.C
  M := S.M
  δ := S.δ
  scale := S.scale
  extra := S.extra
  H n := S.H (k n)
  W i n := S.W i (k n)
  cp := S.cp
  sp := S.sp
  wick := ⟨fun n => S.wick.first (k n),fun n => S.wick.second (k n),fun n => S.wick.fourth (k n)⟩
  weight n := S.weight (k n)
  actual n := S.actual (k n)
  gaussian n := S.gaussian (k n)
  identify n := S.identify (k n)
  shell n := S.shell (k n)

variable (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))

include law hf hr in
lemma compare_boxes (n : ℕ) (v : A.RealV) (x : R3) :
    atSourcePoint A g m lin n 1 f (chooseBox f hf.compact) x v =
      reading A g m n 1 r (-x) (recenter f hf.compact x) v := by
  let b := chooseBox f hf.compact
  let q := b.r + r
  have h₁ : b.R + 2 ≤ (q:ℝ) := b.radius.trans (by exact_mod_cast Nat.le_add_right b.r r)
  have h₂ : R + 2 ≤ (q:ℝ) := hr.trans (by exact_mod_cast Nat.le_add_left r b.r)
  exact (law.independent b.bounded b.radius h₁ n v x).trans
    (law.independent hf hr h₂ n v x).symm

include G floor lin law hf hr

theorem Context.odd_probe_eq (n : ℕ) :
    G.oddProbe floor lin law f hf.compact n (1,0) = F.readProbe r f hf.compact .odd n := by
  unfold oddProbe
  rw [LinearMap.comp_apply,odd_lead]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold scalarProbe
  rw [compare_boxes lin law hf hr n _ x]; rfl

theorem Context.square_probe_eq (n : ℕ) :
    G.evenProbe floor lin law f hf.compact n (1,0,0) = F.readProbe r f hf.compact .quadratic n := by
  unfold evenProbe
  rw [LinearMap.comp_apply,even_lead]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold scalarProbe
  rw [compare_boxes lin law hf hr n _ x]; rfl

theorem Context.fourth_probe_eq (n : ℕ) :
    G.evenProbe floor lin law f hf.compact n (0,1,0) = F.readProbe r f hf.compact .quartic n := by
  unfold evenProbe
  rw [LinearMap.comp_apply,fourth_lead]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold scalarProbe
  rw [compare_boxes lin law hf hr n _ x]; rfl

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
