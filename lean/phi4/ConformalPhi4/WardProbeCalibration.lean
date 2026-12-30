import ConformalPhi4.WardProbeBasis

/-! Calibration fields for either chart, also after a norm-contracting
forgetful map such as the one used in the lagged realization. -/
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
open Abstract (Reading)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) {a : ℝ} (ha : 0 < a)
  (samples : F.Samples r f hf.compact a (chartPrice D U C f))

include G floor law lin hf hr ha samples

theorem Context.odd_calibration :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∀ (π : (ℝ × Y) →ₗ[ℝ] (ℝ × A.Center (-1))),
    (∀ x, ‖π x‖ ≤ ‖x‖) → π (e Y) = (1,0) →
    let probe := fun i => (G.oddProbe floor lin law f hf.compact i).comp π
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ (∀ i x, |probe i x| ≤ K * ‖x‖) ∧
      Reading .odd ε (fun i => probe i (e Y)) (c + K*ε^(1/3:ℝ)) := by
  letI := A.centerAdd (-1)
  letI := A.centerScalar (-1)
  intro π hπ he probe
  have hk := chartPrice_nn D U G.cp f
  refine ⟨_,a/4,hk,by positivity,fun i x => ?_,?_⟩
  · exact (G.oddProbe_cost floor lin law hf.compact i (π x)).trans
      (mul_le_mul_of_nonneg_left (hπ x) hk)
  have eq : (fun i => probe i (e Y)) = F.readProbe r f hf.compact .odd := by
    funext i
    change G.oddProbe floor lin law f hf.compact i (π (e Y)) = _
    rw [he]; exact G.odd_probe_eq floor lin law hf hr i
  rw [eq]
  exact ⟨samples.odd⟩

theorem Context.even_calibration :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∀ (π : (ℝ × ℝ × Y) →ₗ[ℝ] (ℝ × ℝ × A.Center 1)),
    (∀ x, ‖π x‖ ≤ ‖x‖) → π (e (ℝ × Y)) = (1,0,0) → π (0,1,0) = (0,1,0) →
    let probe := fun i => (G.evenProbe floor lin law f hf.compact (i+1)).comp π
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ (∀ i x, |probe i x| ≤ K * ‖x‖) ∧
      Reading .quadratic ε (fun i => probe i (e (ℝ × Y))) (c + K*ε^(1/3:ℝ)) ∧
      Reading .quartic ε (fun i => probe i (0,1,0)) (c + 2*K*ε^(1/3:ℝ)) := by
  letI := A.centerAdd 1
  letI := A.centerScalar 1
  intro π hπ h₂ h₄ probe
  have hk := chartPrice_nn D U G.cp f
  refine ⟨_,a/4,hk,by positivity,fun i x => ?_,?_,?_⟩
  · exact (G.evenProbe_cost floor lin law hf.compact (i+1) (π x)).trans
      (mul_le_mul_of_nonneg_left (hπ x) hk)
  · have eq : (fun i => probe i (e (ℝ × Y))) = fun i => F.readProbe r f hf.compact .quadratic (i+1) := by
      funext i
      change G.evenProbe floor lin law f hf.compact (i+1) (π (e (ℝ × Y))) = _
      rw [h₂]; exact G.square_probe_eq floor lin law hf hr _
    rw [eq]
    exact ⟨sampledAt samples.quadratic (·+1)⟩
  have eq : (fun i => probe i (0,1,0)) = fun i => F.readProbe r f hf.compact .quartic (i+1) := by
    funext i
    change G.evenProbe floor lin law f hf.compact (i+1) (π (0,1,0)) = _
    rw [h₄]; exact G.fourth_probe_eq floor lin law hf hr _
  rw [eq]
  exact ⟨sampledAt samples.quartic (·+1)⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
