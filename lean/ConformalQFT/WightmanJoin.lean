import ConformalQFT.WightmanBoundary
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Reflection on the tube reverses the order in the first word.
Joining two positive tuples after this reflection lands in the full
tube, including when either tuple is empty. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1200000
variable {n m : ℕ} {z : Points n} {w : Points m} {x : Sites n} {y : Sites m}

def mirror (a : TubePoint) : TubePoint := fun i => conj (a i)
def joined (z : Points n) (w : Points m) : Points (n+m) :=
  Fin.append (fun i => mirror (z i.rev)) w

lemma mirror_wick (x : R3) : mirror (wick x) = wick (timePlane.θ x) := by
  rw [← flip_theta,flip_formula]
  funext i
  fin_cases i <;> simp [wick,mirror]
  ring

lemma mirror_reverse {a b : TubePoint} (h : a-b ∈ upper) :
    mirror b-mirror a ∈ upper := by
  have he : mirror b-mirror a = reflectZ (a-b) := by
    funext i; simp [mirror,reflectZ]
  change timelike (imag _)
  rw [he,imag_reflect]
  exact h

lemma mirror_cross {a b : TubePoint} (ha : a ∈ upper) (hb : b ∈ upper) :
    b-mirror a ∈ upper := by
  rw [sub_eq_add_neg,show -mirror a = reflectZ a from rfl]
  exact upper_add hb (reflect_closed (upper_sub ha))

lemma joined_mem (hz : z ∈ buffer n 0) (hw : w ∈ buffer m 0) : joined z w ∈ tube (n+m) := by
  obtain ⟨hz₁,hz₂⟩ := in_buffer.mp hz
  obtain ⟨hw₁,hw₂⟩ := in_buffer.mp hw
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at h <;>
    simp only [joined,Fin.append_left,Fin.append_right]
  · exact mirror_reverse (hz₂ _ _ (Fin.rev_lt_rev.mpr (by omega)))
  · exact mirror_cross (hz₁ _) (hw₁ _)
  · omega
  · exact hw₂ _ _ (by omega)

def turn (n m : ℕ) : Fin (n+m) → Fin (n+m) :=
  Fin.append (fun i => i.rev.castAdd m) (Fin.natAdd n)

lemma turn_twice (n m : ℕ) : Function.Involutive (turn n m) := by
  intro i
  cases i using Fin.addCases <;> simp [turn]

def turnPerm (n m : ℕ) : Equiv.Perm (Fin (n+m)) := (turn_twice n m).toPerm

lemma joined_rotate (x : Sites n) (y : Sites m) :
    joined (rotate x) (rotate y) = rotate (KernelRP.glue (x,y) ∘ turnPerm n m) := by
  change joined _ _ = rotate (KernelRP.glue (x,y) ∘ turn n m)
  funext i
  cases i using Fin.addCases <;>
    simp only [joined,turn,rotate,KernelRP.glue,Fin.append_left,Fin.append_right,
      Function.comp_apply,mirror_wick]

lemma joined_analytic_right (z : Points n) (w : Points m) : AnalyticAt ℂ (joined z) w := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i => simp only [joined,Fin.append_left]; exact analyticAt_const
  | right i =>
    simp only [joined,Fin.append_right]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => TubePoint) i).analyticAt _

def dualLine (z : Points n) (w : Points m) (t : ℂ) := joined (lineTo z (conj t)) w

lemma dualLine_analytic (z : Points n) (w : Points m) (t : ℂ) :
    AnalyticAt ℂ (dualLine z w) t := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [dualLine,joined,Fin.append_left]
    refine analyticAt_pi_iff.mpr fun j => ?_
    simp only [mirror,lineTo,Function.comp_apply,tilt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_add,map_mul,starRingEnd_self_apply]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  | right i => simp only [dualLine,joined,Fin.append_right]; exact analyticAt_const

open private glue_conf from ConformalQFT.PointRPApprox

lemma gram_turn {S : Moments} (h3 : E3 S) (hx : x ∈ euclideanBuffer n 0)
    (hy : y ∈ euclideanBuffer m 0) :
    (S (n+m) (KernelRP.glue (x,y) ∘ turnPerm n m) : ℂ) = gramAt S x y := by
  have hX := euclidean_conf le_rfl hx
  have hY := euclidean_conf le_rfl hy
  exact congrArg Complex.ofReal (h3 _ _ _ (glue_conf hX.1 hY.1 hX.2.1 hY.2.1))

end
end ConformalQFT.Spacetime.Wick
