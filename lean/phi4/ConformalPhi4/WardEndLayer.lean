import ConformalPhi4.WardEndInput

/-! The actual zero-field layer, with the kernel of the normalized
terminal functional as null space. -/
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
variable (F : Frame A g m C B) (I : EndPoint.Input A g m) (cuts : Cuts A g m)

lemma unit_data (k : ℕ) : (F.unitR k).val.val = unitMark A g m k {Δ₀} := by
  obtain ⟨K,hK,hu⟩ := F.exact_unit k
  rw [unit_eq (K := K) hK]
  exact hu

lemma unit_start (k : ℕ) : EndPoint.start A g m k false = (F.unitR k).val.val := by
  rw [F.unit_data]
  funext X φ
  simp [EndPoint.start]

lemma free_start (k : ℕ) : EndPoint.start A g m k true = (F.freeR k (F.unitR k)).val.val := by
  rw [F.free_formula,← F.unit_start]
  rfl

include I cuts in
theorem eval_unit (k : ℕ) : terminalMap A (I.bound k) (F.unitR k) = 1 := by
  have h := I.normalized cuts k false
  rw [F.unit_start] at h
  exact h

include I cuts in
theorem eval_free (k : ℕ) : terminalMap A (I.bound (k+1)) (F.freeR k (F.unitR k)) = 1 := by
  have h := I.normalized cuts k true
  rw [F.free_start] at h
  exact h

include I cuts in
theorem preserve (k : ℕ) : F.freeR k (F.unitR k) - F.unitR (k+1) ∈
    LinearMap.ker (terminalMap A (I.bound (k+1))) := by
  rw [LinearMap.mem_ker]
  exact (map_sub (terminalMap A (I.bound (k+1))) (F.freeR k (F.unitR k)) (F.unitR (k+1))).trans
    (sub_eq_zero.mpr ((F.eval_free I cuts k).trans (F.eval_unit I cuts (k+1)).symm))

lemma unitR_even (k : ℕ) : A.realEven (F.unitR k) = F.unitR k :=
  Subtype.ext (unit_fixed (F.even_unit k))

def layer (k : ℕ) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    Abstract.Layer A.RealV := by
  letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  exact ⟨realStar A,A.realEven,realEven_proj,reflected A,F.unitR k,F.unitR_even k,
    LinearMap.ker (terminalMap A (I.bound k)),terminalMap A (I.bound k),terminal_star (I.bound k),
    terminal_even (I.bound k),le_rfl,F.eval_unit I cuts k⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
