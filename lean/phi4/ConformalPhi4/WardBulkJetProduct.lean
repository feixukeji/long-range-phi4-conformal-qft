import ConformalPhi4.WardBulkJetChange

/-! Product and exponential rules on all field jets simultaneously. -/
open Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1400000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {F G : ℂ → E → ℂ} {f g : E → ℂ}
namespace JetChange
open EntireJet

lemma dir_mul (hf : ContDiff ℝ (n+1:ℕ) f) (hg : ContDiff ℝ (n+1:ℕ) g) (v x : E) :
    atDir (fun y => f y*g y) v x = f x*atDir g v x + atDir f v x*g x := by
  change fderiv ℝ (f*g) x v = _
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  change f x*atDir g v x + g x*atDir f v x = _
  rw [mul_comm (g x)]

lemma dir_exp (hf : ContDiff ℝ (n+1:ℕ) f) (v x : E) :
    atDir (fun y => Complex.exp (f y)) v x = Complex.exp (f x) * atDir f v x := by
  unfold atDir
  rw [(hf.differentiable (by simp) x).hasFDerivAt.cexp.fderiv]
  rfl

theorem mul (H : JetChange n F f) (K : JetChange n G g) :
    JetChange n (fun z x => F z x * G z x) (fun x => f x * G 0 x + F 0 x * g x) := by
  induction n generalizing F G f g with
  | zero =>
    refine ⟨H.entire.mul K.entire,(H.smooth.mul (K.entire.smooth 0)).add
      ((H.entire.smooth 0).mul K.smooth),fun j hj x v => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [iteratedFDeriv_zero_apply]
    exact (H.value x).mul (K.value x)
  | succ n ih =>
    refine assemble (H.entire.mul K.entire) ((H.smooth.mul (K.entire.smooth 0)).add
      ((H.entire.smooth 0).mul K.smooth)) (fun x => (H.value x).mul (K.value x)) (fun v => ?_)
    have he : slot (fun z x => F z x * G z x) v =
        fun z x => F z x*slot G v z x + slot F v z x*G z x :=
      funext fun z => funext fun x => dir_mul (H.entire.smooth z) (K.entire.smooth z) v x
    have h := (ih H.lower (K.direction v)).add (ih (H.direction v) K.lower)
    rw [he]
    refine Eq.mp (congrArg (JetChange n _) ?_) h
    funext x
    have h₁ := H.smooth.mul (K.entire.smooth 0)
    have h₂ := (H.entire.smooth 0).mul K.smooth
    rw [show atDir (fun y => f y*G 0 y + F 0 y*g y) v x =
        atDir (fun y => f y*G 0 y) v x + atDir (fun y => F 0 y*g y) v x from
      congrArg (fun d : E →L[ℝ] ℂ => d v)
        (fderiv_fun_add (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x)),
      dir_mul H.smooth (K.entire.smooth 0),dir_mul (H.entire.smooth 0) K.smooth]
    unfold atDir slot
    ring

theorem exp (H : JetChange n F f) :
    JetChange n (fun z x => Complex.exp (F z x)) (fun x => Complex.exp (F 0 x)*f x) := by
  induction n with
  | zero =>
    refine ⟨H.entire.exp,(H.entire.smooth 0).cexp.mul H.smooth,fun j hj x v => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [iteratedFDeriv_zero_apply]
    exact (H.value x).cexp
  | succ n ih =>
    refine assemble H.entire.exp ((H.entire.smooth 0).cexp.mul H.smooth)
      (fun x => (H.value x).cexp) (fun v => ?_)
    have he : slot (fun z x => Complex.exp (F z x)) v =
        fun z x => Complex.exp (F z x)*slot F v z x :=
      funext fun z => funext fun x => dir_exp (H.entire.smooth z) v x
    rw [he]
    refine Eq.mp (congrArg (JetChange n _) ?_) ((ih H.lower).mul (H.direction v))
    funext x
    rw [dir_mul (H.entire.smooth 0).cexp H.smooth,dir_exp (H.entire.smooth 0)]
    unfold atDir slot
    ring

end JetChange
end
end ConformalPhi4.BMS
