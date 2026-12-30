import ConformalPhi4.WardAutonomousStep

/-! Return the mixed jets to layer zero and iterate along the autonomous orbit. -/
open Finset
open scoped ENNReal
namespace ConformalPhi4
open Flow Flow.FC BMS Tiling Classical
noncomputable section

theorem BMS.polymerNorm_weight_mono {L i : ℕ} {p q : ℝ} (hp : p ≤ q)
    (f : Finset Blk → ℝ≥0∞) : polymerNorm L i p f ≤ polymerNorm L i q f := by
  refine iSup_mono fun _ => ENNReal.tsum_le_tsum fun X => mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))) zero_le
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hp (by positivity))

namespace Flow.FC.DCutoff

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε p C : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}

abbrev Family (A : D.Dynamics P ε) := ∀ X, Activity A.S.rg.σ A.S.rg.hσ X

def fieldSize (A : D.Dynamics P ε) (p : ℝ) (w : Family A) :=
  globalFieldNorm P.L 0 p A.S.rg.h P.κ (fun X => w X)
def starSize (A : D.Dynamics P ε) (p : ℝ) (w : Family A) :=
  globalZeroNorm P.L 0 p A.S.rg.t (fun X => w X)

structure Mark (A : D.Dynamics P ε) where
  y : Blk
  w : Family A
  support : SupportedOnPolymers P.L 0 (fun X => w X)
  anchor : ∀ X, y ∉ X → ∀ φ, w X φ = 0
  field : fieldSize A 0 w ≠ ⊤
  star : starSize A 0 w ≠ ⊤

def Transition (p C g m : ℝ) (k : ℕ) (v w : Mark A) : Prop :=
  w.y = blockAtLayer 0 (up (L := P.L) v.y) ∧
  (∃ (K : Family A) (T : StepLine A.J.M P.odd (A.input g m k) K v.w v.y),
    (fun X => (K X).toFun) = A.bulkInput g m k ∧
    (fun X => (w.w X).toFun) = relabelRemainder P.L 0 1 T.marked) ∧
  fieldSize A p w.w ≤ ENNReal.ofReal C * fieldSize A 0 v.w ∧
  starSize A p w.w ≤ ENNReal.ofReal C * (starSize A 0 v.w +
    ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * fieldSize A 0 v.w)

set_option maxHeartbeats 900000 in
theorem MarkedBound.next (H : D.MarkedBound P p ε C) (hp : 0 ≤ p)
    (hc : A.Critical g m) (k : ℕ) (v : Mark A) :
    ∃ w : Mark A, Transition p C g m k v w := by
  obtain ⟨K,T,hK,hf,hz⟩ := H A g m hc k v.y v.w v.support v.anchor v.field v.star
  let f := relabelRemainder P.L 0 1 T.marked
  have hr (X) : Regular (f X) := by
    by_cases hx : IsPoly P.L 0 X
    · exact relabelRemainder_regular P.odd.pos (fun Y _ => T.regular_marked Y) X hx
    · rw [show f X = fun _ => 0 from funext (relabelRemainder_supported T.marked X hx)]
      exact Regular.const _
  let w : Family A := fun X => (hr X).choose
  have hw : (fun X => (w X).toFun) = f := funext fun X => (hr X).choose_spec
  have hreg (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (T.marked X) := by
    obtain ⟨J,hJ⟩ := T.regular_marked X
    rw [← hJ]; exact J.smooth
  have h₁ : fieldSize A p w ≤ ENNReal.ofReal C * fieldSize A 0 v.w := by
    unfold fieldSize
    rw [hw,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hreg]
    exact hf
  have h₂ : starSize A p w ≤ ENNReal.ofReal C * (starSize A 0 v.w +
      ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * fieldSize A 0 v.w) := by
    unfold starSize
    rw [hw,relabelRemainder_globalZeroNorm P.odd.pos _ _ hreg]
    exact hz
  refine ⟨⟨blockAtLayer 0 (up (L := P.L) v.y),w,?_,?_,?_,?_⟩,
    rfl,⟨K,T,hK,hw⟩,h₁,h₂⟩
  · rw [hw]; exact relabelRemainder_supported _
  · intro X hx φ
    rw [congrFun hw X]
    unfold f relabelRemainder
    split_ifs with hX
    · apply T.off
      intro hu
      apply hx
      have h := mem_image_of_mem (blockAtLayer 0) hu
      rwa [image_blockAtLayer_image hX.2] at h
    · rfl
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.field)
      ((polymerNorm_weight_mono (L := P.L) (i := 0) hp (fun X => fieldNorm A.S.rg.h P.κ (w X))).trans h₁)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨v.star,ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.field⟩))
      ((polymerNorm_weight_mono (L := P.L) (i := 0) hp (fun X => zeroFieldNorm A.S.rg.t (w X))).trans h₂)

/-- One sequence, with no bound on the number of steps or the starting depth. -/
theorem MarkedBound.iterate (H : D.MarkedBound P p ε C) (hp : 0 ≤ p)
    (hc : A.Critical g m) (k : ℕ) (v : Mark A) :
    ∃ w : ℕ → Mark A, w 0 = v ∧ ∀ i, Transition p C g m (k+i) (w i) (w (i+1)) := by
  choose F hF using fun i u => H.next hp hc (k+i) u
  let w := Nat.rec (motive := fun _ => Mark A) v F
  exact ⟨w,rfl,fun i => hF i (w i)⟩

end Flow.FC.DCutoff
end
end ConformalPhi4
