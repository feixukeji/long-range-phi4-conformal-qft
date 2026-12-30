import ConformalPhi4.WardLag
import ConformalPhi4.WardPointMarch

/-! Real centered paths. One spare power on the insertion is paid by
the projected coordinates at the preceding scale. -/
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

structure Track (F : Frame A g m C B) (k : ℕ) (odd : Bool) where
  v : ℕ → A.RealV
  α : ℕ → ℝ
  parity : ∀ i, Parity A (PairPlan.sign odd) (v i).val.val
  zero : ∀ i, odd → α i = 0
  step : ∀ i, F.freeR (k+i) (v i) = v (i+1) + α i • F.unitR (k+i+1)

namespace Track
variable (q : Track F k odd)
def Fits (b : ℕ → ℝ) : Prop :=
  ∀ i, Spare (q.v i).val (b i) ∧ |q.α i| ≤ b i

include G in
theorem after (i : ℕ) :
    Spare (q.v (i+1)).val
      (2*C * Anchored.size (q.v i).val + |q.α i| * Spare.unitPrice P) := by
  have he : q.v (i+1) = F.freeR (k+i) (q.v i) - q.α i • F.unitR (k+i+1) := by
    rw [q.step]; abel
  rw [he]
  exact (F.free_spare G.cp G.step _ _).sub ((F.unit_spare G.spare _).smul _)

variable {L : ℕ → Module.End ℝ (ℝ × X)} {S : ℕ → Module.End ℝ (ℝ × Y)}
  (p : Abstract.Lagged L S t) (z : ℝ × X)

include G in
theorem envelope
    (hb : ∀ i, Anchored.size (q.v i).val ≤ a * ‖it L i z‖ ∧ |q.α i| ≤ ‖it L i z‖)
    (hz : ∃ H, Spare (q.v 0).val (H * ‖z‖)) :
    ∃ H : ℝ, 0 ≤ H ∧ q.Fits (fun i => H * ‖it S i (p.start z)‖) := by
  obtain ⟨h,hh⟩ := hz
  let D₀ := 2*C*a + Spare.unitPrice P
  let H := max 1 (max h (D₀/t))
  have h₁ : 1 ≤ H := le_max_left _ _
  have h₂ : h ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : D₀ ≤ H*t := (div_le_iff₀ p.pos).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have h₀ := zero_le_one.trans h₁
  refine ⟨H,h₀,fun i => ⟨?_,(hb i).2.trans ((p.control z i).1.trans
    (le_mul_of_one_le_left (norm_nonneg _) h₁))⟩⟩
  cases i with
  | zero => exact hh.mono (mul_le_mul h₂ (p.control z 0).1 (norm_nonneg _) h₀)
  | succ i =>
    apply (q.after G i).mono
    have hc := G.cp
    have hp := Spare.unit_pos P
    calc
      _ ≤ 2*C * (a * ‖it L i z‖) + ‖it L i z‖ * Spare.unitPrice P :=
        add_le_add (mul_le_mul_of_nonneg_left (hb i).1 (by positivity))
          (mul_le_mul_of_nonneg_right (hb i).2 hp.le)
      _ = D₀ * ‖it L i z‖ := by unfold D₀; ring
      _ ≤ (H*t) * ‖it L i z‖ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (p.control z i).2 h₀

lemma anchored (P : Plan N) (i : ℕ) : anchorAt P.L Δ₀ i = Δ₀ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [anchor_step,ih,parent_origin]

include G in
theorem path (h : q.Fits b) (n : ℕ) :
    ∃ V : PointPath A g m C B (k+n) Δ₀ odd 1 (fun i => b (n+i)),
      (∀ i, (V.v i).val.val = (q.v (n+i)).val.val) ∧ (∀ i, V.α i = q.α (n+i)) ∧
      Spare (V.v 0).val (b n) := by
  obtain ⟨_,_,ops⟩ := G.ops
  let E (i : ℕ) := (ops.maps (k+n+i) (anchorAt P.L Δ₀ i)).choose
  let v (i : ℕ) : RealAt A (anchorAt P.L Δ₀ i) :=
    ⟨A.move (anchored P i).symm (q.v (n+i)).val,by
      change RealData _
      rw [move_val]; exact (q.v _).property⟩
  have hv (i : ℕ) : (v i).val.val = (q.v (n+i)).val.val := move_val _ _
  have hs (i : ℕ) : Spare (v i).val (b (n+i)) := (h _).1.move _
  refine ⟨⟨rfl,v,fun i => q.α (n+i),E,fun i => ?_,fun i => (hs i).size_le,
    fun i => ?_,fun i => ?_,fun i => q.zero _,fun i => ?_⟩,hv,fun _ => rfl,hs 0⟩
  · rw [hv]; exact q.parity _
  · rw [one_mul]; exact hs _
  · rw [one_mul]; exact (h _).2
  · rw [(E i).free_formula F.critical,hv,hv,anchored,Nat.add_assoc k n i,
      ← Nat.add_assoc n i 1,← F.free_formula,q.step]
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,F.unit_data]

end Track
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
