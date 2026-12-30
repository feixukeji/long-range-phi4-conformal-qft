import ConformalPhi4.Abstract.Basic

/-! The second mark can live at an arbitrary fine block and move to
a different coarse block. Its two input costs are N_h and the mixed
norm. The first mark and the joined activity use the source layers. -/
noncomputable section
namespace ConformalPhi4.Abstract
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

structure HolesAt (l l' : Layer X) (ε C gain : ℝ) (S : Module.End ℝ X) (T : Y →ₗ[ℝ] Z)
    (size mix : Y → ℝ) (size' value : Z → ℝ) where
  pair : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ
  next : X →ₗ[ℝ] Z →ₗ[ℝ] ℝ
  joined : X →ₗ[ℝ] Y →ₗ[ℝ] X
  restrict : Module.End ℝ Z
  separate : Prop
  contact : ¬separate → next = 0
  split : ∀ u v, pair u v = next (S u) (T v) + l'.value (joined u v)
  merge_h : ∀ u v, ‖joined u v‖ ≤ C * gain * ‖u‖ * size v
  merge_mix : ∀ u v, l'.mix ε (joined u v) ≤ C * gain * ‖u‖ * mix v
  unit_hole : ∀ v, next l'.unit v = value v - value (restrict v)
  restriction : ∀ v, |value (restrict v)| ≤ C * gain * size' v
  connected : ∀ u v, |next u v - l'.value u * value v| ≤ C * gain * ‖u‖ * size' v

def HolesAt.same {l l' : Layer X} {ε C gain : ℝ} {S T : Module.End ℝ X}
    (H : HolesAt l l' ε C gain S T (‖·‖) (l.mix ε) (‖·‖) l'.value) :
    Holes l l' ε C gain S T :=
  ⟨H.pair,H.next,H.joined,H.restrict,H.separate,H.contact,H.split,H.merge_h,H.merge_mix,
    H.unit_hole,H.restriction,H.connected⟩

/-- Pair evaluation with one more integration. -/
def liftedPair (S : Module.End ℝ X) (T : Y →ₗ[ℝ] Z) (N : X →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (J : X →ₗ[ℝ] Y →ₗ[ℝ] X) (E : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => N (S u) (T v) + E (J u v))
    (by intros; simp [add_add_add_comm])
    (by intros; simp [mul_add])
    (by intros; simp [add_add_add_comm])
    (by intros; simp [mul_add])

end ConformalPhi4.Abstract
end
