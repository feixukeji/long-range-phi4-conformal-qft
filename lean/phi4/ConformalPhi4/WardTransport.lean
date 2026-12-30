import ConformalPhi4.WardEndLayer
import ConformalPhi4.WardTransportChange

/-! Lemma 3.1 as transport between successive real layers.
The main price uses only the data fixed before L. -/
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
open Volume

def mainPrice (K : ℝ) := max (4096^8) (4096^8 * K)
def errorPrice (P : Plan N) (B : ℝ) := max B (max P.starCost (scalarPrice P))

lemma errorPrice_ge (P : Plan N) (B : ℝ) : scalarPrice P ≤ errorPrice P B :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma errorPrice_pos (P : Plan N) (B : ℝ) : 0 < errorPrice P B :=
  (scalarPrice_pos P).trans_le (errorPrice_ge _ _)

lemma bigger_mix (B : ℝ) (v : A.RealV) : A.mixInput v.val ≤
    realStar A v + errorPrice P B * ε^(9/4:ℝ) * Anchored.size v.val := by
  have h : P.starCost ≤ errorPrice P B := (le_max_left _ _).trans (le_max_right _ _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg A.S.small.range.1.le _)) (apply_nonneg _ _))

lemma free_costs (k : ℕ) (v : A.RealV) :
    let K := mainPrice P.K₀
    let J := errorPrice P B
    let m := realStar A v + J * ε^(9/4:ℝ) * Anchored.size v.val
    Anchored.size (F.mainR k v).val ≤ K * Anchored.size v.val ∧
    realStar A (F.mainR k v) ≤ K * m ∧
    Anchored.size (F.freeR k v-F.mainR k v).val ≤ J*ε^(1/4:ℝ)*Anchored.size v.val ∧
    realStar A (F.freeR k v-F.mainR k v) ≤ J*ε*m := by
  intro K J m
  have hn : 0 < K := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4096^8) (le_max_left _ _)
  have hj : 0 < J := errorPrice_pos P B
  have hb : B ≤ J := le_max_left _ _
  have he := A.S.small.range.1
  obtain ⟨h₁,h₂⟩ := F.main_estimates k v
  obtain ⟨h₃,h₄⟩ := F.error_estimates k v
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)),
    h₂.trans (mul_le_mul (le_max_right _ _) (bigger_mix B v) (mix_nonneg _) hn.le),
    h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
      (Real.rpow_nonneg he.le _)) (apply_nonneg _ _)),
    h₄.trans (mul_le_mul (mul_le_mul_of_nonneg_right hb he.le) (bigger_mix B v)
      (mix_nonneg _) (mul_nonneg hj.le he.le))⟩

def transport {j : E3 → ℝ} {b : ℝ} (k : ℕ) (Q : Change F k j b) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    Abstract.Transport (F.layer I cuts k) (F.layer I cuts (k+1))
      (mainPrice P.K₀) (errorPrice P B) b ε (mass j) := by
  letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  refine ⟨F.freeR k,F.mainR k,Q.map,F.free_parity k,F.reflect k,F.preserve I cuts k,
    fun v => (F.free_costs k v).1,fun v => (F.free_costs k v).2.1,
    fun v => (F.free_costs k v).2.2.1,fun v => (F.free_costs k v).2.2.2,?_,Q.centered⟩
  rintro p p' (⟨rfl,rfl⟩|⟨rfl,rfl⟩) v
  · exact ⟨Q.field v,Q.field_diag v⟩
  · exact ⟨Q.mix v,Q.mix_diag v⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
