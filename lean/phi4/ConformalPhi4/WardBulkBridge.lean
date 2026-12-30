import ConformalPhi4.WardOddSample
import ConformalPhi4.WardBulkFamily
import ConformalPhi4.WardGasPath

/-! Exact interface between the spatial and bulk representations.
The fixed-box statement has a limit taken after differentiating the
trajectory. It is equivalent to the required infinite-lattice sum. -/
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
variable (lin : LinearRead A g m) (law : ProbeLaw A g m)
  {a : ℝ} (p : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ))
  (samples : F.Samples r f p.test.compact a (chartPrice D U C f))
  (gaps : Gaps P C B ε)
local notation "O" => A.Center (-1)
local notation "E" => A.Center 1
local notation "Z₁" => ℝ × O
local notation "Z₂" => ℝ × ℝ × E
local notation "Y₁" => O × Z₁
local notation "Y₂" => E × Z₂
variable (laws : MobileLaws A g m) (reg : RegionSmall P B ε)

def Integrated (F : Frame A g m C B) (q : Track F 0 false) :=
  ∀ (f : Test) (hf : HasCompactSupport f) (n l : ℕ),
    Tendsto (F.bulkBox n l f hf) atTop (𝓝 (pointIntegral A g m q.v n l f))

include G floor lin in
theorem Context.box_limit (n l : ℕ) (hf : HasCompactSupport f) :
    Tendsto (F.bulkBox n l f hf) atTop (𝓝 (F.canonicalJ n l f)) := by
  have h := G.bulk_sum floor lin n l f hf
  rw [← velocity_eq] at h
  refine (h.comp grid_exhaustion).congr fun r => sum_congr rfl fun z _ => ?_
  exact blockResponse_eq lin n l hf z _

include G floor lin in
theorem Context.integrated_iff (q : Track F 0 false) :
    Integrated F q ↔ ∀ (f : Test), HasCompactSupport f → ∀ n l,
      F.canonicalJ n l f = pointIntegral A g m q.v n l f := by
  constructor
  · intro h f hf n l
    exact tendsto_nhds_unique (G.box_limit floor lin n l hf) (h f hf n l)
  intro h f hf n l
  rw [← h f hf]
  exact G.box_limit floor lin n l hf

include G floor lin in
theorem Context.integrated_sum_iff (q : Track F 0 false) :
    Integrated F q ↔ ∀ n l (f : Test), HasCompactSupport f →
      HasSum (fun z => F.blockResponse lin n l f z
        (it F.critical.tangent n (initialTangent F.critical F.small))) (pointIntegral A g m q.v n l f) := by
  rw [G.integrated_iff floor lin q]
  exact ⟨fun h n l f hf => h f hf n l ▸ G.bulk_sum floor lin n l f hf,
    fun h f hf n l => (G.bulk_sum floor lin n l f hf).unique (h n l f hf)⟩

def Context.pointBulk (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
    (q : Track F 0 false) (h : Integrated F q) :
    Abstract.Bulk A.Stable ε (bulkRate P) (bulkError P ε) (pointIntegral A g m q.v) where
  T := F.critical.tangent
  init := initialTangent F.critical F.small
  lam _ := A.S.rg.lam
  hyp := F.critical.tangent_hyp
  mark := F.blockResponse lin
  sum := (G.integrated_sum_iff floor lin q).mp h
  majorant := G.majorant floor lin

def Context.pointMass (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
    (q : Track F 0 false) (h : Integrated F q) (f : Test) (hf : HasCompactSupport f)
    (hc : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      Abstract.Reading .quadratic ε (fun n => -(G.bulk floor lin).test hf 1 n (e A.Stable))
        (c+C*bulkDrift P ε) ∧
      ∀ n x, |(G.bulk floor lin).test hf 1 n (x-x.1 • e A.Stable)| ≤ C * A.S.rg.nonmass x) :
    Abstract.MassInput (G.pointBulk floor lin q h) where
  f₀ := f
  support := hf
  S := A.S.rg.nonmass
  D := bulkDrift P ε
  τ := bulkDrift P ε
  dn := Critical.drift_nonneg A
  tn := Critical.drift_nonneg A
  zero := Critical.nonmass_zero A
  drift := F.critical.drift
  separation := Critical.drift_separation A
  calibration := hc

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
