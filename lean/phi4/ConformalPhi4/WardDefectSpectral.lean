import ConformalPhi4.WardMobileRuns
import ConformalPhi4.WardDefectPath

/-! Both the local and the integrated terms use the same orbit.
The zeroth envelope slot is the finite cost of the bare observable. -/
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
open Dichotomy
variable {F} (G : Context F U) {a t : ℝ}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "O" => A.Center (-1)
local notation "E" => A.Center 1
local notation "Z₁" => ℝ × O
local notation "Z₂" => ℝ × ℝ × E
variable (F)
local notation "R₂" => E × Z₂
variable {F} (H : MobileLaws A g m) (hR : RegionSmall P B ε)
    (hD : MobileFloor A g m)

include G H hR hD in
theorem Context.defect_spectral :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∃ S : ℕ → Module.End ℝ (ℝ × ℝ × R₂), ∃ t > (0:ℝ),
    ∃ p : Abstract.Lagged (fun i => F.even (1+i)) S t, ∃ z : Z₂,
    p.drop (0,1,0) = (0,1,0) ∧
    Abstract.EvenColumns S (Wick.rate P.L ε .square) (Wick.rate P.L ε .fourth)
      (evenLoss P B ε) (evenHeight P C B * ε) ∧
    ∃ q : Track F 0 false, (q.v 0).val.val = defectMark A g m ∧
      (∀ i, (q.v (i+1)).val = F.readEven (1+i) (p.drop (it S i (p.start z)))) ∧
      (∃ a : ℝ, 0 ≤ a ∧ q.Fits (fun i => a * includeBare (fun j => ‖it S j (p.start z)‖) i)) ∧
      ∀ {R M : ℝ} (f : Test) (hf : BoundedTest R M f) (r : ℕ), R+2 ≤ (r:ℝ) →
        Abstract.Runs P.L (scalingDimension ε) false (includeBare (fun j => ‖it S j (p.start z)‖))
          (atPoint A g m r f hf.compact q.v) := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  obtain ⟨S,t,ht,p,z,hp,hS,q,hq,hr,a,ha,h⟩ := G.defect_path
  exact ⟨S,t,ht,p,z,hp,hS,q,hq,hr,⟨a,ha,h⟩,fun f hf r hR' =>
    G.track_runs H hR hD hf hR' _ ha q h⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
