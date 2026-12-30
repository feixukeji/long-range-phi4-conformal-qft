import ConformalPhi4.WardMobileRuns
import ConformalPhi4.WardCenteredContact

/-! The derivative on the point-centered tiling, with the actual
spectral orbit and the original gaps. -/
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
open MobileSource
variable {F} (G : Context F U) (H : MobileLaws A g m)
  (hR : RegionSmall P B ε)
open Dichotomy
local notation "O" => A.Center (-1)
local notation "Y₁" => O × (ℝ × O)
variable (hD : MobileFloor A g m)

include G in
theorem Context.slope_path :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ S : ℕ → Module.End ℝ (ℝ × Y₁), ∃ t > (0:ℝ),
    ∃ p : Abstract.Lagged (fun i => F.odd (0+i)) S t, ∃ z : ℝ × O,
    Abstract.OddColumns S (Wick.rate P.L ε .linear) (oddLoss P B ε)
        (columnPrice P C B .linear * ε) ∧
    (F.readOdd 0 z).val = derivativeData A g m Δ₀ 0 ∧
    ∃ a : ℝ, 0 ≤ a ∧ (F.oddTrack 0 z).Fits (fun i => a * ‖it S i (p.start z)‖) := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨S,⟨p⟩,hS⟩ := F.lagged_odd 0
  obtain ⟨z,hz,hsp,_⟩ := F.derivative_center
  exact ⟨S,_,p.pos,p,z,hS,hz,G.odd_envelope 0 z hsp p⟩

include G H hR hD in
theorem Context.slope_runs :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ S : ℕ → Module.End ℝ (ℝ × Y₁), ∃ t > (0:ℝ),
    ∃ p : Abstract.Lagged (fun i => F.odd (0+i)) S t, ∃ z : ℝ × O,
    Abstract.OddColumns S (Wick.rate P.L ε .linear) (oddLoss P B ε)
        (columnPrice P C B .linear * ε) ∧
    ∃ w : ℕ → A.RealV, (∀ n, (w n).val.val =
        propagate A g m 0 0 (derivativeData A g m Δ₀ 0) n) ∧
    (∀ n, (w n).val = F.readOdd n (p.drop (it S n (p.start z)))) ∧
    ∀ {R M : ℝ} (f : Test) (_hf : BoundedTest R M f) (r : ℕ), R+2 ≤ (r:ℝ) →
      Abstract.Runs P.L (scalingDimension ε) true (fun i => ‖it S i (p.start z)‖)
        (atPoint A g m r f _hf.compact w) := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨S,t,ht,p,z,hS,hz,a,ha,hq⟩ := G.slope_path
  let q := F.oddTrack 0 z
  have h₀ : (q.v 0).val.val = derivativeData A g m Δ₀ 0 := hz
  refine ⟨S,t,ht,p,z,hS,q.v,fun n => by rw [q.odd_image,h₀],?_,fun f hf r hr =>
    G.track_runs H hR hD hf hr _ ha q hq⟩
  intro n
  rw [p.read]
  change F.readOdd (0+n) (F.oddIt 0 n z) = F.readOdd n (F.oddIt 0 n z)
  rw [zero_add]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
