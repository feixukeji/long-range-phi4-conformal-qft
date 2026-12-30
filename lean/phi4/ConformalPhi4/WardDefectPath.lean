import ConformalPhi4.WardSpectralTracks
import ConformalPhi4.WardDefectCenter

/-! Place the entire defect into one reflected even trajectory. The
first step precedes the two-column orbit used in the Ward input. -/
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

def includeBare (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => r i

lemma even_shift (z : Z₂) (i : ℕ) :
    F.evenIt 0 (i+1) z = F.evenIt 1 i (F.even 0 z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change F.even (0+(i+1)) (F.evenIt 0 (i+1) z) =
      F.even (1+i) (F.evenIt 1 i (F.even 0 z))
    rw [ih,zero_add,Nat.add_comm i 1]

lemma even_shift_read (z : Z₂) (i : ℕ) :
    ((F.evenTrack 0 z).v (i+1)).val =
      ((F.evenTrack 1 (F.even 0 z)).v i).val ∧
    (F.evenTrack 0 z).α (i+1) = (F.evenTrack 1 (F.even 0 z)).α i := by
  rw [even_track_v,even_track_v,even_track_scalar,even_track_scalar,even_shift,
    zero_add,Nat.add_comm i 1]
  exact ⟨rfl,rfl⟩

variable {F}
include G in
theorem Context.defect_path :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∃ S : ℕ → Module.End ℝ (ℝ × ℝ × R₂), ∃ t > (0:ℝ),
    ∃ p : Abstract.Lagged (fun i => F.even (1+i)) S t, ∃ z : Z₂,
    p.drop (0,1,0) = (0,1,0) ∧
    Abstract.EvenColumns S (Wick.rate P.L ε .square) (Wick.rate P.L ε .fourth)
      (evenLoss P B ε) (evenHeight P C B * ε) ∧
    ∃ q : Track F 0 false, (q.v 0).val.val = defectMark A g m ∧
      (∀ i, (q.v (i+1)).val = F.readEven (1+i) (p.drop (it S i (p.start z)))) ∧
      ∃ a : ℝ, 0 ≤ a ∧ q.Fits (fun i => a * includeBare (fun j => ‖it S j (p.start z)‖) i) := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  obtain ⟨S,p,hp,hS⟩ := F.lagged_even 1
  obtain ⟨z₀,hz,hs,_⟩ := F.defect_center
  let q := F.evenTrack 0 z₀
  let z := F.even 0 z₀
  have h₀ : (q.v 0).val = F.readEven 0 z₀ := rfl
  have h₁ : (q.v 1).val = F.readEven 1 z := (F.even_shift_read z₀ 0).1
  have hafter := q.after G 0
  rw [h₁] at hafter
  obtain ⟨a,ha,h⟩ := G.even_envelope 1 z hafter p
  let b := max a (max (defectPrice A g m) |q.α 0|)
  have hb : a ≤ b := le_max_left _ _
  refine ⟨S,_,p.pos,p,z,hp,hS,q,hz,?_,b,ha.trans hb,fun i => ?_⟩
  · intro i
    rw [p.read]
    exact (F.even_shift_read z₀ i).1
  cases i with
  | zero =>
    change Spare (q.v 0).val (b * 1) ∧ |q.α 0| ≤ b * 1
    rw [mul_one,h₀]
    exact ⟨hs.mono ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  | succ i =>
    obtain ⟨hv,hα⟩ := F.even_shift_read z₀ i
    have he := mul_le_mul_of_nonneg_right hb (norm_nonneg (it S i (p.start z)))
    change Spare ((F.evenTrack 0 z₀).v (i+1)).val _ ∧ |(F.evenTrack 0 z₀).α (i+1)| ≤ _
    rw [hv,hα]
    exact ⟨(h i).1.mono he,(h i).2.trans he⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
