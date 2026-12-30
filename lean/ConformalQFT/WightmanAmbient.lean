import ConformalQFT.WightmanDistance

/-! Complexification of the null-cone chart. The ambient bilinear form
restricts to the Lorentzian metric and becomes Euclidean in the Wick
coordinates. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Matrix ComplexConjugate
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1050000

abbrev Space := Fin 5 → ℂ
abbrev End := Space →ₗ[ℂ] Space

def bil (x y : Space) : ℂ :=
  x 1*y 1 + x 2*y 2 - x 0*y 0 + x 3*y 4 + x 4*y 3

def sqr (z : TubePoint) := (z 1)^2+(z 2)^2-(z 0)^2
def embed (z : TubePoint) : Space := ![z 0,z 1,z 2,1,-sqr z/2]
def realVec (x : Ambient) : Space := fun i => x i
def re (u : Space) : Ambient := fun i => (u i).re
def im (u : Space) : Ambient := fun i => (u i).im
def bar (u : Space) : Space := fun i => conj (u i)
def unitTime : Space := ![1,0,0,0,0]

lemma bil_symm (x y : Space) : bil x y = bil y x := by unfold bil; ring
lemma bil_add (x y z : Space) : bil (x+y) z = bil x z + bil y z := by
  simp only [bil,Pi.add_apply]; ring
lemma bil_sub (x y z : Space) : bil (x-y) z = bil x z - bil y z := by
  simp only [bil,Pi.sub_apply]; ring
lemma bil_smul (a : ℂ) (x y : Space) : bil (a • x) y = a * bil x y := by
  simp only [bil,Pi.smul_apply,smul_eq_mul]; ring
lemma bil_add' (x y z : Space) : bil x (y+z) = bil x y + bil x z := by
  rw [bil_symm,bil_add,bil_symm y,bil_symm z]
lemma bil_sub' (x y z : Space) : bil x (y-z) = bil x y - bil x z := by
  rw [bil_symm,bil_sub,bil_symm y,bil_symm z]
lemma bil_smul' (a : ℂ) (x y : Space) : bil x (a • y) = a * bil x y := by
  rw [bil_symm,bil_smul,bil_symm]

@[simp] lemma bil_time (x : Space) : bil unitTime x = -x 0 := by simp [bil,unitTime]
@[simp] lemma bil_time' (x : Space) : bil x unitTime = -x 0 := by rw [bil_symm,bil_time]
@[simp] lemma bil_real (x : Ambient) : bil (realVec x) (realVec x) = ↑(metric x) := by
  simp [bil,realVec,metric]; ring
@[simp] lemma bil_embed (z : TubePoint) : bil (embed z) (embed z) = 0 := by
  simp [bil,embed,sqr]; ring
lemma bil_dist (z w : TubePoint) : -2*bil (embed z) (embed w) = sqr (z-w) := by
  simp [bil,embed,sqr]; ring

lemma sqr_wick (x : R3) : sqr (wick x) = (‖x‖^2:ℝ) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [sqr,wick,mul_pow]
  ring

def Orthogonal (L : End) := ∀ u v, bil (L u) (L v) = bil u v

lemma Orthogonal.comp {A B : End} (hA : Orthogonal A) (hB : Orthogonal B) :
    Orthogonal (A.comp B) := by
  intro u v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hA,hB]

def extend (A : Motion) : End where
  toFun u := fun i => ∑ j, (A.val i j : ℂ)*u j
  map_add' u v := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma extend_apply (A : Motion) (u : Space) (i : Fin 5) :
    extend A u i = ∑ j, (A.val i j : ℂ)*u j := rfl

lemma extend_real (A : Motion) (x : Ambient) : extend A (realVec x) = realVec (A.val *ᵥ x) := by
  funext i
  simp [realVec,extend_apply,Matrix.mulVec,dotProduct]

lemma expand (u : Space) : realVec (re u) + Complex.I • realVec (im u) = u := by
  funext i
  simp only [realVec,re,im,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I,
    Complex.re_add_im]

lemma extend_orthogonal (A : Motion) : Orthogonal (extend A) := by
  have he (x : Ambient) :
      bil (extend A (realVec x)) (extend A (realVec x)) = bil (realVec x) (realVec x) := by
    rw [extend_real,bil_real,bil_real,A.property.2]
  have h (x y : Ambient) :
      bil (extend A (realVec x)) (extend A (realVec y)) = bil (realVec x) (realVec y) := by
    have h' := he (x+y)
    rw [show realVec (x+y) = realVec x+realVec y by funext i; simp [realVec],
      map_add,bil_add,bil_add,bil_add',bil_add',bil_add',bil_add',he,he,
      bil_symm (extend A (realVec y)) (extend A (realVec x)),bil_symm (realVec y) (realVec x)] at h'
    linear_combination h'/2
  intro u v
  rw [← expand u,← expand v]
  simp only [map_add,map_smul,bil_add,bil_smul,bil_add',bil_smul',h]

@[simp] lemma extend_one (u : Space) : extend 1 u = u := by
  funext i
  simp [extend_apply,Matrix.one_apply,apply_ite Complex.ofReal,ite_mul]

lemma extend_mul (A B : Motion) (u : Space) :
    extend (A*B) u = extend A (extend B u) := by
  rw [← expand u]
  simp only [map_add,map_smul,extend_real,Matrix.mulVec_mulVec,Motion.mul_val]

lemma extend_bar (A : Motion) (u : Space) : extend A (bar u) = bar (extend A u) := by
  funext i
  simp [bar,extend_apply]

def denom (L : End) (z : TubePoint) := L (embed z) 3
def act (L : End) (z : TubePoint) : TubePoint :=
  fun i => L (embed z) (i.castAdd 2) / denom L z

lemma null_project {u : Space} (hu : bil u u = 0) (h : u 3 ≠ 0) :
    u = u 3 • embed (fun i => u (i.castAdd 2)/u 3) := by
  change u = u 3 • ![u 0/u 3,u 1/u 3,u 2/u 3,1,
    -((u 1/u 3)^2+(u 2/u 3)^2-(u 0/u 3)^2)/2]
  funext i
  fin_cases i <;> simp <;> field_simp
  unfold bil at hu
  linear_combination hu

variable {A B : End} {z w : TubePoint}
lemma project (hA : Orthogonal A) (hz : denom A z ≠ 0) :
    A (embed z) = denom A z • embed (act A z) :=
  null_project ((hA _ _).trans (bil_embed z)) hz

lemma distance (hA : Orthogonal A) (hz : denom A z ≠ 0) (hw : denom A w ≠ 0) :
    sqr (z-w) = denom A z * denom A w * sqr (act A z-act A w) := by
  rw [← bil_dist,← bil_dist,← hA (embed z) (embed w),project hA hz,project hA hw,bil_smul,bil_smul']
  ring

lemma denom_mul (A : Motion) {B : Motion} (hz : denom (extend B) z ≠ 0) :
    denom (extend (A*B)) z = denom (extend A) (act (extend B) z) * denom (extend B) z := by
  change extend (A*B) (embed z) 3 = _
  rw [extend_mul,project (extend_orthogonal B) hz,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

lemma act_mul (A : Motion) {B : Motion} (hz : denom (extend B) z ≠ 0) :
    act (extend (A*B)) z = act (extend A) (act (extend B) z) := by
  funext i
  rw [act,denom_mul _ hz,extend_mul,project (extend_orthogonal B) hz,
    map_smul,Pi.smul_apply,smul_eq_mul,mul_comm (denom (extend B) z),mul_div_mul_right _ _ hz]
  rfl

end
end ConformalQFT.Spacetime.Projective
