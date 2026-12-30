import ConformalPhi4.WardHoleJoin
import ConformalPhi4.Abstract.HolesAt

/-! The real two-mark update. The first anchor is the source block.
The second mark is transported to its own parent. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open Volume EndPoint
variable (F : Frame A g m C B) {j : E3 → ℝ} {a b d : ℝ}
  (Q : Change F k j b) (E : Operators A g m C B k y)
  (M : MergeMap A g m k j Δ₀ y a) {z : Blk} (hz : parentMark P.L y = z)
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m)
  (hε : EndPoint.Small P ε) (hl : Limits A g m)
  {J : ℝ}
  (hd : d = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) d)
  (W : MergeMap A g m k j Δ₀ y (J * (2:ℝ)^(-d/2)))

lemma parent_level (hz : parentMark P.L y = z) : z.lev = 0 := by subst z; rfl

def holesAt (Q : Change F k j b) (E : Operators A g m C B k y)
    (hz : parentMark P.L y = z) (I : EndPoint.Input A g m) (cuts : Cuts A g m)
    (hε : EndPoint.Small P ε) (hl : Limits A g m)
    (hd : d = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) d)
    (W : MergeMap A g m k j Δ₀ y (J * (2:ℝ)^(-d/2))) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    Abstract.HolesAt (X := A.RealV) (Y := RealAt A y) (Z := RealAt A z) (F.layer I cuts k) (F.layer I cuts (k+1)) ε (max J 4)
      ((2:ℝ)^(-d/2)) (F.freeR k + Q.map) (other F.critical E hz)
      (fun v => Anchored.size v.val) (fun v => A.combined v.val)
      (fun v => Anchored.size v.val) (readReal (A := A) (x := z) g m (k+1)) := by
  letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let N := EndPoint.next F.critical hε hl (x := Δ₀) rfl (parent_level hz) (k+1)
  let V := (F.layer I cuts (k+1)).value
  let M := joinReal F.critical W
  let T := other F.critical E hz
  have hp : 0 ≤ (2:ℝ)^(-d/2) := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left J 4) hp
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right J 4) hp
  have hgap := gap_move hd hz
  refine ⟨Abstract.liftedPair (X := A.RealV) (Y := RealAt A y) (Z := RealAt A z) (F.freeR k + Q.map) T N M V,N,M,restrictReal A z {Δ₀},
    ¬ Tch P.L Δ₀ z,?_,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro h
    exact next_touch F.critical hε hl rfl (parent_level hz) (k+1) (not_not.mp h)
  · intro u v
    exact (join_cost W F.critical u v).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (apply_nonneg _ _)) (apply_nonneg _ _))
  · intro u v
    exact (join_cost W F.critical u v).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (apply_nonneg _ _)) (combined_nn _))
  · exact next_unit F.critical hε hl rfl (parent_level hz) (k+1) (F.unitR _) (F.unit_data _)
  · intro v
    have h : (1:ℝ) ≤ max J 4 := le_trans (by norm_num) (le_max_right J _)
    exact (read_restrict F.critical hε hl (parent_level hz) F.small (k+1) {Δ₀}
      (by simp [Level,Δ₀]) hgap v).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hp h) (apply_nonneg _ _))
  · intro u v
    exact (next_connected F.critical hε hl rfl (parent_level hz) F.small (k+1) hgap u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (apply_nonneg _ _)) (apply_nonneg _ _))

/-- On a common anchor the result inhabits the original single-space interface. -/
def holes (Q : Change F k j b) (I : EndPoint.Input A g m) (cuts : Cuts A g m)
    (hε : EndPoint.Small P ε) (hl : Limits A g m)
    (W : MergeMap A g m k j Δ₀ Δ₀ (J * (2:ℝ)^(-(0:ℝ)/2))) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    Abstract.Holes (F.layer I cuts k) (F.layer I cuts (k+1)) ε (max J 4) ((2:ℝ)^(-(0:ℝ)/2))
      (F.freeR k + Q.map) (F.freeR k) := by
  letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  exact Abstract.HolesAt.same (F.holesAt Q (F.step k) (parent_origin P)
    I cuts hε hl (Or.inl rfl) W)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
