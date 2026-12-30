import ConformalPhi4.WardCentralTrack
import ConformalPhi4.WardFrameChart

/-! Lifting both center charts to physical paths. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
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

def oddIt (k i : ℕ) (z : Z₁) : Z₁ :=
  letI := A.centerAdd (-1)
  letI := A.centerScalar (-1)
  it (fun j => F.odd (k+j)) i z

def evenIt (k i : ℕ) (z : Z₂) : Z₂ :=
  letI := A.centerAdd 1
  letI := A.centerScalar 1
  it (fun j => F.even (k+j)) i z

private lemma oddStep (i : ℕ) (z : Z₁) :
    (F.step i).central (F.readOdd i z) =
      F.readOdd (i+1) (F.odd i z) + (0:ℝ) • F.unit (i+1) := by
  rw [zero_smul,add_zero,F.odd_exact]

private lemma evenStep (i : ℕ) (z : Z₂) :
    (F.step i).central (F.readEven i z) =
      F.readEven (i+1) (F.even i z) + F.unitCoeff i z • F.unit (i+1) :=
  (F.even_exact i z).trans (add_comm _ _)

lemma physical_parity {δ : ℝ} {w : A.V Δ₀} (hw : w ∈ A.physical Δ₀ δ) :
    Volume.Parity A (δ:ℂ) w.val := by
  have h := marked_parity hw
  have he : Volume.values (A.representative w) = w.val := rep_eq w
  rwa [he] at h

def oddTrack (k : ℕ) (z : Z₁) : Track F k true where
  v i := ⟨F.readOdd (k+i) (F.oddIt k i z),
    ((physical_iff _).mp (F.readOdd_mem _ _)).1⟩
  α _ := 0
  parity i := by
    have h := physical_parity (F.readOdd_mem (k+i) (F.oddIt k i z))
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,PairPlan.sign,ite_true,ite_false,Bool.false_eq_true] using h
  zero _ _ := rfl
  step i := Subtype.ext (F.oddStep (k+i) (F.oddIt k i z))

def evenTrack (k : ℕ) (z : Z₂) : Track F k false where
  v i := ⟨F.readEven (k+i) (F.evenIt k i z),
    ((physical_iff _).mp (F.readEven_mem _ _)).1⟩
  α i := F.unitCoeff (k+i) (F.evenIt k i z)
  parity i := by
    have h := physical_parity (F.readEven_mem (k+i) (F.evenIt k i z))
    simpa only [Complex.ofReal_one,PairPlan.sign,ite_true,ite_false,Bool.false_eq_true] using h
  zero _ h := by contradiction
  step i := Subtype.ext (F.evenStep (k+i) (F.evenIt k i z))

lemma initial_spare (r : (ℝ × X) →ₗ[ℝ] A.V Δ₀) (z : ℝ × X) (h : Spare (r z) a) :
    ∃ H, Spare (r z) (H * ‖z‖) := by
  by_cases hz : z = 0
  · have H := h.smul 0
    rw [zero_smul,abs_zero,zero_mul] at H
    exact ⟨0,by rw [hz,map_zero,zero_mul]; exact H⟩
  exact ⟨a/‖z‖,by rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]; exact h⟩

lemma read_large (v : A.V Δ₀) {a x : ℝ} (h : A.combined v ≤ a * x) :
    Anchored.size v ≤ a / ε^2 * x := by
  have he := A.S.small.range.1
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact (le_max_right _ _).trans h

theorem odd_track_cost (k : ℕ) (z : Z₁) (i : ℕ) :
    letI := A.centerAdd (-1)
    Anchored.size ((F.oddTrack k z).v i).val ≤
      oddReadPrice P / ε^2 * ‖F.oddIt k i z‖ ∧
    |(F.oddTrack k z).α i| ≤ ‖F.oddIt k i z‖ := by
  let := A.centerAdd (-1)
  exact ⟨read_large _ (F.read_odd_cost (k+i) (F.oddIt k i z)),abs_zero.trans_le (norm_nonneg _)⟩

theorem even_scalar_cost (i : ℕ) (v : Z₂) :
    letI := A.centerAdd 1
    |F.unitCoeff i v| ≤ ‖v‖ := by
  let := A.centerAdd 1
  rw [unitCoeff_apply,← Real.norm_eq_abs]
  refine (F.critical.coeff_small v.2.2.property F.small F.coeff i .scalar).trans ?_
  rw [← center_norm]
  exact (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 8)).trans
    ((norm_snd_le v.2).trans (norm_snd_le v))

lemma even_track_v (k : ℕ) (z : Z₂) (i : ℕ) :
    ((F.evenTrack k z).v i).val = F.readEven (k+i) (F.evenIt k i z) := rfl

lemma even_track_scalar (k : ℕ) (z : Z₂) (i : ℕ) :
    (F.evenTrack k z).α i = F.unitCoeff (k+i) (F.evenIt k i z) := by
  have he : (F.evenTrack k z).α = fun j => F.unitCoeff (k+j) (F.evenIt k j z) := rfl
  exact congrFun he i

theorem even_track_cost (k : ℕ) (z : Z₂) (i : ℕ) :
    letI := A.centerAdd 1
    Anchored.size ((F.evenTrack k z).v i).val ≤
      evenReadPrice P / ε^2 * ‖F.evenIt k i z‖ ∧
    |(F.evenTrack k z).α i| ≤ ‖F.evenIt k i z‖ := by
  let := A.centerAdd 1
  rw [even_track_v,even_track_scalar]
  exact ⟨read_large _ (F.read_even_cost (k+i) (F.evenIt k i z)),F.even_scalar_cost (k+i) (F.evenIt k i z)⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
