import ConformalPhi4.WardChartTracks
import ConformalPhi4.WardFrameGap

/-! The original column constants also work with a copy of the
preceding layer in the remainder. -/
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
local notation "R₁" => O × Z₁
local notation "R₂" => E × Z₂
local notation "h₁" => columnPrice P C B Wick.Power.linear * ε
local notation "h₂" => evenHeight P C B * ε
local notation "d₁" => oddLoss P B ε
local notation "d₂" => evenLoss P B ε

lemma losses_pos (P : Plan N) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < oddLoss P B ε ∧ 0 < evenLoss P B ε := by
  have hₐ := oddRate_pos P ε
  have hᵦ := Dynamics.evenRate_pos P ε
  have ha := unitSwap_pos P
  have hb := swapPrice_pos P .linear
  have hc := swapPrice_pos P .square
  have hd := swapPrice_pos P .fourth
  unfold oddLoss evenLoss freePrice
  constructor <;> positivity

theorem lagged_odd (k : ℕ) :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ S : ℕ → Module.End ℝ (ℝ × R₁),
      Nonempty (Abstract.Lagged (fun i => F.odd (k+i)) S (min d₁ h₁)) ∧
      Abstract.OddColumns S (Wick.rate P.L ε .linear) d₁ h₁ := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  have he := A.S.small.range.1
  have ht := lt_min (losses_pos P B he).1 (mul_pos (columnPrice_pos P C B .linear) he)
  obtain ⟨S,p,h⟩ := Abstract.lagOdd (fun i => F.odd (k+i)) ht
  exact ⟨S,⟨p⟩,h (rate_pos P .linear ε) (min_le_left _ _) (min_le_right _ _)
    ⟨fun i => F.odd_columns.wick (k+i),fun i => F.odd_columns.projected (k+i)⟩⟩

theorem lagged_even (k : ℕ) :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∃ S : ℕ → Module.End ℝ (ℝ × ℝ × R₂),
    ∃ p : Abstract.Lagged (fun i => F.even (k+i)) S (min d₂ h₂),
      p.drop (0,1,0) = (0,1,0) ∧
      Abstract.EvenColumns S (Wick.rate P.L ε .square) (Wick.rate P.L ε .fourth) d₂ h₂ := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  have he := A.S.small.range.1
  have hh : 0 < evenHeight P C B := (columnPrice_pos P C B .square).trans_le (le_max_left _ _)
  have ht := lt_min (losses_pos P B he).2 (mul_pos hh he)
  obtain ⟨S,p,hq,h⟩ := Abstract.lagEven (fun i => F.even (k+i)) ht
  exact ⟨S,p,hq,h (rate_pos P .square ε) (rate_pos P .fourth ε)
    (min_le_left _ _) (min_le_right _ _)
    ⟨fun i => F.even_columns.wick₂ (k+i),fun i => F.even_columns.wick₄ (k+i),
      fun i => F.even_columns.projected (k+i)⟩⟩

variable {F}

include G in
theorem Context.odd_envelope (k : ℕ) (z : Z₁) (hz : Spare (F.readOdd k z) a) :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∀ {S : ℕ → Module.End ℝ (ℝ × Y)}
      (p : Abstract.Lagged (fun i => F.odd (k+i)) S t),
    ∃ H : ℝ, 0 ≤ H ∧ (F.oddTrack k z).Fits (fun i => H * ‖it S i (p.start z)‖) := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  intro S p
  exact (F.oddTrack k z).envelope G p z (F.odd_track_cost k z)
    (initial_spare (F.readOdd k) z hz)

include G in
theorem Context.even_envelope (k : ℕ) (z : Z₂) (hz : Spare (F.readEven k z) a) :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∀ {S : ℕ → Module.End ℝ (ℝ × Y)}
      (p : Abstract.Lagged (fun i => F.even (k+i)) S t),
    ∃ H : ℝ, 0 ≤ H ∧ (F.evenTrack k z).Fits (fun i => H * ‖it S i (p.start z)‖) := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  intro S p
  exact (F.evenTrack k z).envelope G p z (F.even_track_cost k z)
    (initial_spare (F.readEven k) z hz)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
