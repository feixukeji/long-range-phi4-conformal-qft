import ConformalPhi4.WardHoleReal
import ConformalPhi4.WardTransportChange

/-! Real operators in a two-mark update. Relabeling the second mark
need not preserve its old anchor. -/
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
open Volume EndPoint
variable (F : Frame A g m C B) {j : E3 → ℝ} {a b d : ℝ}
  (Q : Change F k j b) (E : Operators A g m C B k y)
  (M : MergeMap A g m k j Δ₀ y a) {z : Blk} (hz : parentMark P.L y = z)

def other (H : A.Critical g m) (E : Operators A g m C B k y)
    (hz : parentMark P.L y = z) : RealAt A y →ₗ[ℝ] RealAt A z :=
  (((A.move hz).comp E.free).comp (A.realSpace y).subtype).codRestrict _ fun v => by
    change RealData (A.move hz (E.free v.val)).val
    rw [move_val]; exact E.real H _ v.property

theorem other_formula (H : A.Critical g m) (v : RealAt A y) :
    (other H E hz v).val.val = toFineLayer P.L (oneMark A g m k 0 v.val.val) := by
  change (A.move hz (E.free v.val)).val = _
  rw [move_val,E.free_formula H]

def joinReal (H : A.Critical g m) (M : MergeMap A g m k j Δ₀ y a) :
    A.RealV →ₗ[ℝ] RealAt A y →ₗ[ℝ] A.RealV :=
  let J (u : A.RealV) (v : RealAt A y) : A.RealV :=
    ⟨A.move (parent_origin P) (M.map u.val v.val),by
      change RealData (A.move (parent_origin P) (M.map u.val v.val)).val
      rw [move_val]; exact M.real H _ _ u.property v.property⟩
  LinearMap.mk₂ ℝ J
    (by intro u u' v; apply Subtype.ext; simp only [J,Submodule.coe_add,map_add,LinearMap.add_apply])
    (by intro c u v; apply Subtype.ext; simp only [J,Submodule.coe_smul_of_tower,map_smul,
      LinearMap.smul_apply])
    (by intro u v v'; apply Subtype.ext; simp only [J,Submodule.coe_add,map_add])
    (by intro c u v; apply Subtype.ext; simp only [J,Submodule.coe_smul_of_tower,map_smul])

lemma join_formula (H : A.Critical g m) (u : A.RealV) (v : RealAt A y) :
    (joinReal H M u v).val.val = toFineLayer P.L (merge A g m k j u.val.val v.val.val) := by
  change (A.move (parent_origin P) (M.map u.val v.val)).val = _
  rw [move_val,M.formula]

lemma join_cost (H : A.Critical g m) (u : A.RealV) (v : RealAt A y) :
    Anchored.size (joinReal H M u v).val ≤ a * Anchored.size u.val * Anchored.size v.val ∧
    A.combined (joinReal H M u v).val ≤ a * Anchored.size u.val * A.combined v.val := by
  have he : (joinReal H M u v).val = A.move (parent_origin P) (M.map u.val v.val) := rfl
  rw [he,(move_size _ _).1,(move_size _ _).2.2]
  exact ⟨M.field _ _,M.mixed _ _⟩

lemma gap_move (hd : d = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) d)
    (hz : parentMark P.L y = z) : d = 0 ∨ BlockGap {Δ₀} {z} d := by
  subst z
  rcases hd with hd|hd
  · exact Or.inl hd
  right
  rintro x hx y' hy'
  rw [mem_singleton] at hx hy'
  subst x y'
  have h := hd (up (L := P.L) Δ₀) (mem_image_of_mem _ (mem_singleton_self _))
    (up (L := P.L) y) (mem_image_of_mem _ (mem_singleton_self _))
  change ∃ i, d + 1 ≤ |((parentMark P.L Δ₀).pos i:ℝ) - (parentMark P.L y).pos i| at h
  rw [parent_origin P] at h
  exact h

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
