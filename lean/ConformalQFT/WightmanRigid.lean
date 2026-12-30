import ConformalQFT.WightmanContraction
import Mathlib.Analysis.Normed.Affine.Isometry

/-! Euclidean isometries on compact words. The action on a field test
uses the inverse isometry. Reflection conjugates the inverse motion to
the adjoint in the half-space form. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1000000
abbrev Rigid := R3 ≃ᵃⁱ[ℝ] R3

def shift (x : R3) : Rigid := AffineIsometryEquiv.vaddConst ℝ x
def flip : Rigid := timePlane.linear.toAffineIsometryEquiv
def dual (A : Rigid) := flip * A⁻¹ * flip

@[simp] lemma rigid_mul (A B : Rigid) (x : R3) : (A*B) x = A (B x) := rfl
@[simp] lemma rigid_one (x : R3) : (1 : Rigid) x = x := rfl
@[simp] lemma shift_apply (a x : R3) : shift a x = x+a := rfl
@[simp] lemma shift_symm (a x : R3) : (shift a).symm x = x-a := rfl
@[simp] lemma shift_zero : shift 0 = 1 := by ext x : 1; simp
@[simp] lemma shift_inv (a : R3) : (shift a)⁻¹ = shift (-a) := by
  ext x : 1
  change x-a = x + -a
  rw [sub_eq_add_neg]
lemma shift_shift (a b : R3) : shift a * shift b = shift (a+b) := by
  ext x : 1
  simp only [rigid_mul,shift_apply]
  abel

lemma flip_theta (x : R3) : flip x = timePlane.θ x := by
  change timePlane.linear x = _
  rw [Plane.θ,Plane.shift,show timePlane.offset = 0 from rfl]
  simp

@[simp] lemma flip_zero : flip 0 = 0 := map_zero timePlane.linear
lemma flip_add (x y : R3) : flip (x+y) = flip x+flip y := map_add timePlane.linear x y
lemma flip_neg (x : R3) : flip (-x) = -flip x := map_neg timePlane.linear x
@[simp] lemma flip_time (x : R3) : flip x 0 = -x 0 := by
  rw [flip_theta]
  simp [Plane.theta_apply,timePlane,EuclideanSpace.inner_single_left]
  ring
@[simp] lemma flip_twice (x : R3) : flip (flip x) = x := by
  simp only [flip_theta,timePlane.involutive x]
@[simp] lemma flip_sq : flip * flip = 1 := by ext x : 1; simp
@[simp] lemma flip_inv : flip⁻¹ = flip := inv_eq_of_mul_eq_one_left flip_sq
@[simp] lemma flip_symm (x : R3) : flip.symm x = flip x :=
  (flip.symm_apply_eq).mpr (flip_twice x).symm

lemma dual_shift (x : R3) : dual (shift x) = shift (-flip x) := by
  ext y : 1
  simp only [dual,shift_inv,rigid_mul,shift_apply,flip_add,flip_twice,flip_neg]

def move (A : Rigid) := pull A.symm.linearIsometryEquiv (A.symm 0)
def carry (A : Rigid) (u : List Test) := u.map (move A)

@[simp] lemma move_apply (A : Rigid) (f : Test) (x : R3) :
    move A f x = f (A.symm x) := by
  rw [move,pull_apply]
  have h : A.symm (x+0) = A.symm.linearIsometryEquiv x + A.symm 0 :=
    A.symm.map_vadd 0 x
  rw [add_zero] at h
  rw [← h]

lemma move_comp (A B : Rigid) (f : Test) : move A (move B f) = move (A*B) f := by
  ext x
  rw [move_apply,move_apply,move_apply]
  rfl

@[simp] lemma move_one (f : Test) : move 1 f = f := by ext x; rw [move_apply]; rfl
@[simp] lemma carry_one (u : List Test) : carry 1 u = u := by
  induction u <;> simp_all [carry]
lemma carry_comp (A B : Rigid) (u : List Test) : carry A (carry B u) = carry (A*B) u := by
  simp [carry,List.map_map,Function.comp_def,move_comp]
lemma carry_append (A : Rigid) (u v : List Test) :
    carry A (u ++ v) = carry A u ++ carry A v := List.map_append

lemma move_support (A : Rigid) (f : Test) :
    tsupport (move A f) = A '' tsupport f := by
  rw [show ⇑(move A f) = f ∘ A.symm.toHomeomorph from funext (move_apply A f),
    tsupport_comp_eq_preimage]
  ext y
  exact ⟨fun h => ⟨_,h,A.apply_symm_apply y⟩,by
    rintro ⟨x,hx,rfl⟩
    change A.symm (A x) ∈ tsupport f
    rwa [A.symm_apply_apply]⟩

lemma carry_inside {D E : Set R3} {u : List Test} (hu : supported D u) {A : Rigid}
    (h : ∀ f ∈ u, ∀ x ∈ tsupport f, A x ∈ E) : supported E (carry A u) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  constructor
  · rw [show ⇑(move A f) = f ∘ A.symm.toHomeomorph from funext (move_apply A f)]
    exact (hu f hf).1.comp_homeomorph _
  · rw [move_support]
    exact image_subset_iff.mpr (h f hf)

lemma carry_val (A : Rigid) (u : List Test) (φ : Config) :
    val (carry A u) φ = val u (act (move A) φ) := by
  induction u <;> simp_all only [carry,List.map_cons,val_cons,val_nil] <;> rfl

lemma act_flip (φ : Config) : act (move flip) φ = timePlane.reflect φ := by
  suffices h : move flip = timePlane.test by rw [h]; rfl
  ext f x
  rw [move_apply,flip_symm,flip_theta,Plane.test_apply]

def expect (ν : Law) (u : List Test) := ∫ φ, val u φ ∂ν

lemma expect_move {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} (hi : IsScaleInvariantField Δ ν)
    (A : Rigid) (u : List Test) : expect ν (carry A u) = expect ν u := by
  have h : MeasurePreserving (act (move A)) ν ν := pull_preserves hi _ _
  unfold expect
  simp_rw [carry_val]
  exact (integral_map h.measurable.aemeasurable
    (val_continuous u).aestronglyMeasurable).symm.trans (by rw [h.map_eq])

lemma gram_expect (ν : Law) (u v : Word) :
    gramWord ν u v = expect ν (carry flip u.val ++ v.val) := by
  simp only [gramWord_eq,expect,val_append,carry_val,act_flip]

lemma expect_exchange (ν : Law) (a b c : List Test) :
    expect ν (a ++ b ++ c) = expect ν (b ++ a ++ c) := by
  unfold expect
  simp only [val_append,mul_comm (val a _) (val b _)]

end
end ConformalQFT.Spacetime.Wick
