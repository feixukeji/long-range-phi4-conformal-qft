import ConformalQFT.Spacetime
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

/-! Matrix group of the conformal compactification and its based paths. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Matrix
namespace ConformalQFT.Spacetime
noncomputable section

abbrev Motion := ↥SO

namespace Motion
lemma unit_det (A : Motion) : IsUnit A.val.det := by rw [A.property.1]; exact isUnit_one

def identity : Motion := ⟨1,Matrix.det_one,by simp⟩
def compose (A B : Motion) : Motion := ⟨A.val * B.val, by
  rw [Matrix.det_mul,A.property.1,B.property.1,mul_one], fun u => by
    rw [← Matrix.mulVec_mulVec,A.property.2,B.property.2]⟩
def reverse (A : Motion) : Motion := ⟨A.val⁻¹,by
  simpa only [A.property.1,mul_one] using Matrix.det_nonsing_inv_mul_det A.val (unit_det A),
  fun u => by rw [← A.property.2 (A.val⁻¹ *ᵥ u), Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (unit_det A),Matrix.one_mulVec]⟩

instance group : Group Motion where
  one := identity
  mul := compose
  inv := reverse
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul _ (unit_det a))

@[simp] lemma one_val : (1 : Motion).val = 1 := rfl
@[simp] lemma mul_val (a b : Motion) : (a*b).val = a.val*b.val := rfl
@[simp] lemma inv_val (a : Motion) : (a⁻¹).val = a.val⁻¹ := rfl

instance topGroup : IsTopologicalGroup Motion where
  continuous_mul := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := by
    have he (a : Motion) : (a⁻¹).val = a.val.adjugate := by
      rw [inv_val, Matrix.inv_def, a.property.1, Ring.inverse_one, one_smul]
    exact Continuous.subtype_mk (continuous_subtype_val.matrix_adjugate.congr
      (fun a => (he a).symm)) _

end Motion

def pos (p : Lift) (t : Time) : Motion := ⟨p.val t,p.property.2 t⟩

@[simp] lemma pos_zero (p : Lift) : pos p 0 = 1 := Subtype.ext p.property.1
@[simp] lemma pos_one (p : Lift) : (pos p 1).val = endpoint p := rfl

@[fun_prop] lemma continuous_pos : Continuous (Function.uncurry pos) := by
  exact (continuous_fst.subtype_val.eval continuous_snd).subtype_mk _

@[fun_prop] lemma continuous_pos_path (p : Lift) : Continuous (pos p) :=
  p.val.continuous.subtype_mk _

@[fun_prop] lemma continuous_pos_time (t : Time) : Continuous (fun p => pos p t) :=
  continuous_pos.comp (continuous_id.prodMk continuous_const)

def pathOf (f : Time → Motion) (hf : Continuous f) (h : f 0 = 1) : Lift :=
  ⟨⟨fun t => (f t).val,continuous_subtype_val.comp hf⟩,
    (congrArg Subtype.val h : (f 0).val = 1),fun t => (f t).property⟩

@[simp] lemma pos_pathOf (f : Time → Motion) (hf : Continuous f) (h : f 0 = 1) (t : Time) :
    pos (pathOf f hf h) t = f t := rfl

lemma lift_ext {p q : Lift} (h : ∀ t, pos p t = pos q t) : p = q :=
  Subtype.ext (ContinuousMap.ext fun t => congrArg Subtype.val (h t))

end
end ConformalQFT.Spacetime
