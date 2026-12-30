import ConformalPhi4.WardFrameColumns

/-! Exact charts for the centered projections. They work for every
terminal functional on the physical layer with the given unit and star.
The realization identities hold before taking the quotient. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀
open Abstract

def readPrice (P : Plan N) (j : Wick.Power) := max (vectorT P) (vectorH P j)

lemma readPrice_pos (P : Plan N) (j : Wick.Power) : 0 < readPrice P j :=
  (vector_pos P j).2.trans_le (le_max_left _ _)

lemma vector_cost (i : ℕ) (j : Wick.Power) :
    A.combined (F.vectorAt i j) ≤ readPrice P j := by
  have he := A.S.small.range.1
  have hl := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hh : ε^2 ≤ ε := by nlinarith
  exact max_le_max (F.vector i j).low
    ((mul_le_mul_of_nonneg_right hh (apply_nonneg _ _)).trans (F.vector i j).high)

lemma read_cost (i : ℕ) (j : Wick.Power) (a r : ℝ) (ha : ‖a‖ ≤ r) :
    A.combined (a • F.vectorAt i j) ≤ readPrice P j * r := by
  rw [combined_smul,mul_comm]
  exact mul_le_mul (F.vector_cost _ _) ha (norm_nonneg _) (readPrice_pos _ _).le

def oddReadPrice (P : Plan N) := readPrice P .linear + 1
def evenReadPrice (P : Plan N) := readPrice P .square + readPrice P .fourth + 1

theorem read_odd_cost (i : ℕ) (v : ℝ × OddZ) :
    letI := A.centerAdd (-1)
    A.combined (F.readOdd i v) ≤ oddReadPrice P * ‖v‖ := by
  let := A.centerAdd (-1)
  rw [readOdd_apply,oddReadPrice,add_mul,one_mul]
  refine (combined_add _ _).trans (add_le_add (F.read_cost _ _ _ _ (norm_fst_le v)) ?_)
  exact (center_norm v.2).symm.trans_le (norm_snd_le _)

theorem read_even_cost (i : ℕ) (v : ℝ × ℝ × EvenZ) :
    letI := A.centerAdd 1
    A.combined (F.readEven i v) ≤ evenReadPrice P * ‖v‖ := by
  let := A.centerAdd 1
  rw [readEven_apply,evenReadPrice,add_mul,add_mul,one_mul]
  refine (combined_add _ _).trans (add_le_add ((combined_add _ _).trans
    (add_le_add (F.read_cost _ _ _ _ (norm_fst_le v))
      (F.read_cost _ _ _ _ ((norm_fst_le v.2).trans (norm_snd_le v))))) ?_)
  exact (center_norm v.2.2).symm.trans_le ((norm_snd_le v.2).trans (norm_snd_le v))

def free (i : ℕ) := (F.step i).central

def oddChart :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∀ (l : ℕ → Layer U), (∀ i, (l i).star = Anchored.starNorm) →
      Chart l F.free F.odd ε (oddReadPrice P) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  intro l hs
  refine ⟨F.readOdd,fun _ => 0,fun i v => ?_,fun i v => ?_⟩
  · rw [free,F.odd_exact,LinearMap.zero_apply,zero_smul,zero_add,sub_self]
    exact Submodule.zero_mem _
  · rw [Layer.mix,hs]
    exact F.read_odd_cost i v

def assembleChart (T : ℕ → Module.End ℝ (ℝ × ℝ × EvenZ))
    (S : ℕ → Module.End ℝ U) (u : ℕ → U)
    (r : ℕ → ℝ × ℝ × EvenZ →ₗ[ℝ] U) (c : ℕ → ℝ × ℝ × EvenZ →ₗ[ℝ] ℝ)
    (he : ∀ i v, S i (r i v) = c i v • u (i+1) + r (i+1) (T i v))
    (hc : ∀ i v, letI := A.centerAdd 1
                 A.combined (r i v) ≤ evenReadPrice P * ‖v‖) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∀ (l : ℕ → Layer U), (∀ i, (l i).star = Anchored.starNorm) → (∀ i, (l i).unit = u i) →
      Chart l S T ε (evenReadPrice P) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := A.centerAdd 1
  let := A.centerScalar 1
  intro l hs hu
  refine ⟨r,c,fun i v => ?_,fun i v => ?_⟩
  · rw [he,hu,sub_self]
    exact Submodule.zero_mem _
  · rw [Layer.mix,hs]
    exact hc i v

def evenChart :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∀ (l : ℕ → Layer U), (∀ i, (l i).star = Anchored.starNorm) → (∀ i, (l i).unit = F.unit i) →
      Chart l F.free F.even ε (evenReadPrice P) := by
  exact assembleChart (A := A) F.even F.free F.unit F.readEven F.unitCoeff F.even_exact F.read_even_cost

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
