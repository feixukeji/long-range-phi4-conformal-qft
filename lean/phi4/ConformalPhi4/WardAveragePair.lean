import ConformalPhi4.WardSlopeMirror
import ConformalPhi4.WardBarePair

/-! The pair term integrated over one neighboring block before
projection. The total charge is finite at each fixed trajectory. -/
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
open Wick ConformalPhi4.Lattice
variable {X : Finset Blk}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open private connected_pair from ConformalPhi4.BMSExtractionGeometry

def averagePoly (A : D.Dynamics P ε) (g m : ℝ) (x y : X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :=
  slope x 0 g m (variance₀ A) φ * avgSlope y D.shell g m (variance₀ A) φ

def averageDataAt (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) :=
  pin A {Δ₀,y} (densityMark A g m {Δ₀,y}
    (averagePoly A g m (leftSite Δ₀ y) (rightSite Δ₀ y)))

def averagePrice (A : D.Dynamics P ε) (g m : ℝ) :=
  let b := slopeCost g m (variance₀ A) A.S.rg.h * avgPrice D.shell g m (variance₀ A) A.S.rg.h
  max (polyPrice A 1 6 b) (polyPrice A 2 6 b)

lemma touch_neighbor (P : Plan N) (hy : y ∈ blocks 1) : Tch P.L Δ₀ y := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  refine (tch_same P.odd.pos 0 _ _).mpr fun i => ?_
  simpa [Δ₀] using mem_box.mp hu i

include F in
theorem average_input (hy : y ∈ blocks 1) :
    ∃ v : A.RealV, v.val.val = averageDataAt A g m y ∧
      Parity A (PairPlan.sign false) v.val.val ∧ Spare v.val (averagePrice A g m) := by
  let X : Finset Blk := {Δ₀,y}
  have hy' := blocks_layer 1 y hy
  have hX : IsPoly P.L 0 X := ⟨connected_pair (touch_neighbor P hy),by simp [X,hy',Δ₀]⟩
  have hc : X.card = 1 ∨ X.card = 2 := by
    by_cases h : Δ₀ = y <;> simp [X,h]
  let z := leftSite Δ₀ y
  let w := rightSite Δ₀ y
  have hz : 0 ∈ cube z.val.pos := origin_cube
  have h₁ := slope_jet z hz (A.trace_bound hX.2) g m (variance₀ A) A.radius_pos
  have hi : Integrable (D.shell : E3 → ℝ) := (sm_cont D.shell).integrable_of_hasCompactSupport D.shell_compact
  obtain ⟨ha,h₂⟩ := avgSlope_bound w (A.trace_bound hX.2) (sm_cont D.shell) hi A.radius_pos
    g m (variance₀ A)
  let b := slopeCost g m (variance₀ A) A.S.rg.h * avgPrice D.shell g m (variance₀ A) A.S.rg.h
  let p := averagePoly A g m z w
  have hp : ∀ φ, p (-φ) = PairPlan.sign false * p φ := by
    intro φ; unfold p averagePoly
    rw [slope_flip _ hz,avgSlope_flip,neg_mul_neg]; simp [PairPlan.sign]
  have hf : ∀ φ, conj (p φ) = p φ := by
    intro φ; simp only [p,averagePoly,Wick.slope,map_mul,Complex.conj_ofReal,avgSlope_real]
  have hb : Budget A.S.rg.h 6 p b := by
    intro φ
    exact ((h₁ φ).mul ⟨ha,h₂ φ⟩ A.radius_pos.le).2.trans_eq (by unfold b; ring)
  have hr : Regular p := (h₁ 0).1.mul ha
  obtain ⟨v,hv,he,hs⟩ := F.polynomial_input hX (show Δ₀ ∈ X by simp [X]) (by omega)
    p hr hf hp (by decide : 6 ≤ 9) (ENNReal.mul_ne_top (slopeCost_fin _ _ _ _)
      (avgPrice_fin _ _ _ _ _)) hb
  refine ⟨v,hv,he,hs.mono ?_⟩
  change polyPrice A X.card 6 b ≤ _
  rcases hc with h|h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
