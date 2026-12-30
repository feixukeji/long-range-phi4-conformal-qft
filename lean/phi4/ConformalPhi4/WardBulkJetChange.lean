import ConformalPhi4.WardWeightDisk

/-! Differentiation in a complex parameter commutes with every real
field jet for algebraic combinations and exponentials. -/
open Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1400000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {F G : ℂ → E → ℂ} {f g : E → ℂ}

structure JetChange (n : ℕ) (F : ℂ → E → ℂ) (f : E → ℂ) : Prop where
  entire : EntireJet n F
  smooth : ContDiff ℝ n f
  deriv : ∀ j ≤ n, ∀ x v,
    HasDerivAt (fun z => iteratedFDeriv ℝ j (F z) x v) (iteratedFDeriv ℝ j f x v) 0

namespace JetChange
open EntireJet
open private EntireJet.slot_id from ConformalPhi4.WardEntire

theorem fixed (hf : ContDiff ℝ n f) : JetChange n (fun _ => f) (fun _ => 0) := by
  refine ⟨.fixed hf,contDiff_const,fun j _ x v => ?_⟩
  simpa using hasDerivAt_const (x := (0:ℂ)) (iteratedFDeriv ℝ j f x v)

theorem scalar {a : ℂ → ℂ} {b : ℂ} (ha : Differentiable ℂ a) (hb : HasDerivAt a b 0) :
    JetChange n (fun z (_ : E) => a z) (fun _ => b) := by
  refine ⟨.scalar ha,contDiff_const,fun j _ x v => ?_⟩
  cases j with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hb
  | succ j =>
    simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    exact hasDerivAt_const _ _

theorem lower (H : JetChange (n+1) F f) : JetChange n F f :=
  ⟨H.entire.lower,H.smooth.of_le (by exact_mod_cast Nat.le_succ n),
    fun j hj => H.deriv j (Nat.le_succ_of_le hj)⟩

theorem value (H : JetChange n F f) (x : E) : HasDerivAt (fun z => F z x) (f x) 0 := by
  simpa only [iteratedFDeriv_zero_apply] using H.deriv 0 (Nat.zero_le n) x Fin.elim0

theorem add (H : JetChange n F f) (K : JetChange n G g) :
    JetChange n (fun z x => F z x + G z x) (fun x => f x + g x) := by
  refine ⟨H.entire.add K.entire,H.smooth.add K.smooth,fun j hj x v => ?_⟩
  have he (z) := fun_iteratedFDeriv_add_apply (x := x) (i := j)
    ((H.entire.smooth z).of_le (by exact_mod_cast hj)).contDiffAt
    ((K.entire.smooth z).of_le (by exact_mod_cast hj)).contDiffAt
  have he' := fun_iteratedFDeriv_add_apply (x := x) (i := j)
    (H.smooth.of_le (by exact_mod_cast hj)).contDiffAt
    (K.smooth.of_le (by exact_mod_cast hj)).contDiffAt
  simp_rw [he,he',add_apply]
  exact (H.deriv j hj x v).add (K.deriv j hj x v)

def atDir (f : E → ℂ) (v x : E) := fderiv ℝ f x v

lemma dir_eq (hf : ContDiff ℝ (n+1 : ℕ) f) (v x : E) {j : ℕ} (hj : j ≤ n) (m : Fin j → E) :
    iteratedFDeriv ℝ j (atDir f v) x m =
      iteratedFDeriv ℝ (j+1) f x (Fin.snoc (α := fun _ => E) m v) :=
  EntireJet.slot_id (f := fun _ => f) (fun _ => hf) v 0 x hj m

theorem direction (H : JetChange (n+1) F f) (v : E) :
    JetChange n (slot F v) (atDir f v) := by
  refine ⟨H.entire.derivative v,((H.smooth.fderiv_right (by simp :
    (n:WithTop ℕ∞)+1 ≤ _)).clm_apply contDiff_const),fun j hj x m => ?_⟩
  simp_rw [fun z => EntireJet.slot_id H.entire.smooth v z x hj m,dir_eq H.smooth v x hj m]
  exact H.deriv _ (Nat.succ_le_succ hj) _ _

theorem assemble (he : EntireJet (n+1) F) (hs : ContDiff ℝ (n+1:ℕ) f)
    (hv : ∀ x, HasDerivAt (fun z => F z x) (f x) 0)
    (hd : ∀ v, JetChange n (slot F v) (atDir f v)) : JetChange (n+1) F f := by
  refine ⟨he,hs,fun j hj x v => ?_⟩
  cases j with
  | zero => simp only [iteratedFDeriv_zero_apply]; exact hv _
  | succ j =>
    have ht := Nat.le_of_succ_le_succ hj
    have h := (hd (v (Fin.last j))).deriv j ht x (Fin.init v)
    simp_rw [fun z => EntireJet.slot_id he.smooth (v (Fin.last j)) z x ht (Fin.init v),
      dir_eq hs (v (Fin.last j)) x ht (Fin.init v),Fin.snoc_init_self] at h
    exact h

end JetChange
end
end ConformalPhi4.BMS
