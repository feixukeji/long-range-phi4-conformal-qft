import ConformalQFT.WightmanStrong

/-! Euclidean rotations in the plane spanned by time and an arbitrary
unit spatial direction. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1400000

def e₀ := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
abbrev Direction := {u : R3 // u 0 = 0 ∧ ‖u‖ = 1}

@[simp] lemma time_self : ⟪e₀,e₀⟫_ℝ = 1 := by simp [e₀]
@[simp] lemma time_coord (v : R3) : ⟪e₀,v⟫_ℝ = v 0 := by simp [e₀,EuclideanSpace.inner_single_left]
@[simp] lemma time_coord' (v : R3) : ⟪v,e₀⟫_ℝ = v 0 := by rw [real_inner_comm,time_coord]
@[simp] lemma e₀_time : e₀ 0 = 1 := by simp [e₀]
@[simp] lemma e₀_one : e₀ 1 = 0 := by simp [e₀]
@[simp] lemma e₀_two : e₀ 2 = 0 := by simp [e₀]

lemma flip_formula (v : R3) : flip v = v - (2 * v 0) • e₀ := by
  change timePlane.linear v = _
  rw [Plane.linear_apply,show timePlane.normal = e₀ from rfl,time_coord]

@[simp] lemma flip_space {v : R3} (h : v 0 = 0) : flip v = v := by
  rw [flip_formula,h,mul_zero,zero_smul,sub_zero]

@[simp] lemma flip_e₀ : flip e₀ = -e₀ := by rw [flip_formula,e₀_time,mul_one,two_smul]; abel
lemma flip_smul (r : ℝ) (x : R3) : flip (r • x) = r • flip x := map_smul timePlane.linear _ _

variable (u : Direction)

@[simp] lemma dir_time : u.val 0 = 0 := u.property.1
@[simp] lemma dir_self : ⟪u.val,u.val⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,u.property.2,one_pow]

def rot (t : ℝ) (v : R3) :=
  v + ((Real.cos t-1)*v 0 - Real.sin t*⟪u.val,v⟫_ℝ) • e₀ +
    ((Real.cos t-1)*⟪u.val,v⟫_ℝ + Real.sin t*v 0) • u.val

lemma rot_time (t : ℝ) (v : R3) : rot u t v 0 =
    Real.cos t*v 0 - Real.sin t*⟪u.val,v⟫_ℝ := by
  simp [rot]
  ring

lemma rot_coord (t : ℝ) (v : R3) : ⟪u.val,rot u t v⟫_ℝ =
    Real.cos t*⟪u.val,v⟫_ℝ + Real.sin t*v 0 := by
  simp only [rot,inner_add_right,real_inner_smul_right,time_coord',dir_time,dir_self]
  ring

@[simp] lemma rot_zero (v : R3) : rot u 0 v = v := by simp [rot]

lemma rot_add (t s : ℝ) (v : R3) : rot u t (rot u s v) = rot u (t+s) v := by
  rw [rot,rot_coord,rot_time,rot,rot,Real.cos_add,Real.sin_add]
  module

lemma rot_adjoint (t : ℝ) (v w : R3) : ⟪rot u t v,w⟫_ℝ = ⟪v,rot u (-t) w⟫_ℝ := by
  simp only [rot,Real.cos_neg,Real.sin_neg,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,time_coord,time_coord',real_inner_comm u.val v]
  ring

def rotationLinear (t : ℝ) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := rot u t
  invFun := rot u (-t)
  left_inv v := by rw [rot_add,neg_add_cancel,rot_zero]
  right_inv v := by rw [rot_add,add_neg_cancel,rot_zero]
  map_add' v w := by
    simp only [rot,PiLp.add_apply,inner_add_right]
    module
  map_smul' r v := by
    simp only [rot,PiLp.smul_apply,smul_eq_mul,real_inner_smul_right,RingHom.id_apply]
    module
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖rot u t v‖^2 = _
    rw [← real_inner_self_eq_norm_sq,rot_adjoint,rot_add,neg_add_cancel,rot_zero,
      real_inner_self_eq_norm_sq]

def rotation (t : ℝ) : Rigid := (rotationLinear u t).toAffineIsometryEquiv

lemma rotation_apply (t : ℝ) (x : R3) : rotation u t x = rot u t x := rfl
@[simp] lemma rotation_zero : rotation u 0 = 1 := by ext x : 1; exact rot_zero u x
@[simp] lemma rotation_inv (t : ℝ) : (rotation u t)⁻¹ = rotation u (-t) := by ext x : 1; rfl

lemma rotation_add (t s : ℝ) : rotation u t * rotation u s = rotation u (t+s) := by
  ext v : 1
  exact rot_add u t s v

lemma rotation_dual (t : ℝ) : dual (rotation u t) = rotation u t := by
  ext v : 1
  have he : ⟪u.val,flip v⟫_ℝ = ⟪u.val,v⟫_ℝ := by
    rw [flip_formula,inner_sub_right,real_inner_smul_right,time_coord',dir_time,mul_zero,sub_zero]
  rw [dual,rotation_inv,rigid_mul,rigid_mul,rotation_apply,rotation_apply,rot,rot]
  simp only [flip_time,he,Real.cos_neg,Real.sin_neg,flip_add,flip_smul,flip_e₀,flip_twice,
    flip_space (dir_time u)]
  module

lemma rotation_shift (t : ℝ) : rotation u t * shift e₀ =
    shift (Real.cos t • e₀ + Real.sin t • u.val) * rotation u t := by
  have he : rotationLinear u t e₀ = Real.cos t • e₀ + Real.sin t • u.val := by
    change rot u t e₀ = _
    rw [rot,time_coord',dir_time,e₀_time]
    module
  ext v : 1
  change rotationLinear u t (v+e₀) = rotationLinear u t v + _
  rw [map_add,he]

lemma rotation_curve : RigidCurve (rotation u) := by
  constructor
  · change Continuous (fun z : ℝ × R3 => rot u z.1 z.2)
    unfold rot
    fun_prop
  · change Continuous (fun z : ℝ × R3 => rot u (-z.1) z.2)
    unfold rot
    fun_prop

end
end ConformalQFT.Spacetime.Wick
