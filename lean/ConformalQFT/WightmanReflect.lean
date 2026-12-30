import ConformalQFT.WightmanAmbient

/-! A rational interpolation between the two real forms. Reflection
in e + A e sends A e to -e, so the remaining factor commutes with
time reversal. Only the transverse part of the normal is varied. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ComplexConjugate
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {u v : Space} {t : ℂ} {A : Motion}

def reflection (v : Space) : End where
  toFun u := u - (2*bil u v / bil v v) • v
  map_add' a b := by
    rw [bil_add,mul_add,add_div,add_smul]; abel
  map_smul' c a := by
    rw [bil_smul,RingHom.id_apply,smul_sub,smul_smul,
      show 2 * (c * bil a v) / bil v v = c * (2 * bil a v / bil v v) by ring]

lemma reflection_apply (v u : Space) :
    reflection v u = u - (2*bil u v / bil v v) • v := rfl

lemma reflection_orthogonal (hv : bil v v ≠ 0) : Orthogonal (reflection v) := by
  intro x y
  rw [reflection_apply,reflection_apply,bil_sub,bil_sub',bil_smul,bil_sub',
    bil_smul',bil_smul',bil_symm v y]
  field_simp
  ring

lemma twice (hv : bil v v ≠ 0) (u : Space) : reflection v (reflection v u) = u := by
  rw [reflection_apply,reflection_apply,bil_sub,bil_smul]
  rw [show 2*(bil u v - 2*bil u v/bil v v*bil v v)/bil v v = -(2*bil u v/bil v v) by
    field_simp; ring,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma bar_bil (u v : Space) : bil (bar u) (bar v) = conj (bil u v) := by
  simp [bar,bil]

lemma bar_reflection (u v : Space) :
    bar (reflection v u) = reflection (bar v) (bar u) := by
  rw [reflection_apply,reflection_apply,bar_bil,bar_bil]
  funext i
  simp [bar,show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]

def tau (u : Space) := bar u - (2 * conj (u 0)) • unitTime

lemma tau_first (u : Space) : tau u 0 = -conj (u 0) := by
  simp [tau,bar,unitTime]; ring
lemma tau_other {i : Fin 5} (h : i ≠ 0) (u : Space) : tau u i = conj (u i) := by
  fin_cases i <;> simp_all [tau,bar,unitTime]

lemma tau_bil (u v : Space) : bil (tau u) (tau v) = conj (bil u v) := by
  rw [tau,tau,bil_sub,bil_smul,bil_sub',bil_sub',bil_smul',bil_smul',bar_bil]
  simp [bar,unitTime,bil]
  ring

lemma tau_sub_smul (u v : Space) (c : ℂ) :
    tau (u-c • v) = tau u - conj c • tau v := by
  funext i
  simp [tau,bar]
  ring

lemma tau_reflection (u : Space) (hv : tau v = -v) :
    tau (reflection v u) = reflection v (tau u) := by
  have h₁ := tau_bil u v
  have h₂ := tau_bil v v
  rw [hv,show -v = (-1:ℂ) • v by simp,bil_smul'] at h₁
  rw [hv,show -v = (-1:ℂ) • v by simp,bil_smul,bil_smul'] at h₂
  rw [reflection_apply,reflection_apply,tau_sub_smul,hv,map_div₀,map_mul,← h₁,← h₂]
  simp only [show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one],neg_one_mul,neg_neg,mul_neg,neg_div,
    neg_smul,smul_neg]

def normal (A : Motion) := unitTime + extend A unitTime

lemma normal_bar (A : Motion) : bar (normal A) = normal A := by
  have h : bar unitTime = unitTime := by funext i; fin_cases i <;> simp [bar,unitTime]
  rw [normal,show bar (unitTime+extend A unitTime) = bar unitTime + bar (extend A unitTime) by
    funext i; simp [bar],← extend_bar,h]

lemma normal_refl (h : bil (normal A) (normal A) ≠ 0) :
    reflection (normal A) (extend A unitTime) = -unitTime := by
  have he : 2*bil (extend A unitTime) (normal A) = bil (normal A) (normal A) := by
    rw [normal,bil_add,bil_add',bil_add',extend_orthogonal A unitTime unitTime]
    simp
    ring
  rw [reflection_apply,he,div_self h,one_smul,normal]
  abel

def transverse (A : Motion) := (reflection (normal A)).comp (extend A)

lemma transverse_tau (h : bil (normal A) (normal A) ≠ 0) (u : Space) :
    tau (transverse A u) = transverse A (tau u) := by
  have h₀ : transverse A unitTime = -unitTime := normal_refl h
  have h₁ := (reflection_orthogonal h).comp (extend_orthogonal A) unitTime u
  change bil (transverse A unitTime) (transverse A u) = _ at h₁
  rw [h₀,show -unitTime = (-1:ℂ) • unitTime by simp,bil_smul,bil_time,bil_time,
    neg_one_mul,neg_neg] at h₁
  have h₂ : bar (transverse A u) = transverse A (bar u) := by
    rw [transverse,LinearMap.comp_apply,LinearMap.comp_apply,bar_reflection,normal_bar,extend_bar]
  rw [tau,h₂,h₁,tau,map_sub,map_smul,h₀,map_neg,mul_neg,neg_smul,smul_neg]

def axis (A : Motion) (t : ℂ) :=
  normal A 0 • unitTime + t • (normal A-normal A 0 • unitTime)

lemma axis_tau (A : Motion) (s : ℝ) : tau (axis A (height s)) = -axis A (height s) := by
  have h (i) : conj (normal A i) = normal A i := congrFun (normal_bar A) i
  funext i
  by_cases hi : i = 0
  · subst i
    rw [tau_first,Pi.neg_apply,show axis A (height s) 0 = normal A 0 by
      simp only [axis,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
        show unitTime 0 = 1 from rfl,mul_one,sub_self,mul_zero,add_zero],h]
  rw [tau_other hi]
  have h' : unitTime i = 0 := by fin_cases i <;> simp_all [unitTime]
  simp [axis,height,h,h']

def deform (A : Motion) (t : ℂ) := (reflection (axis A t)).comp (transverse A)

lemma deform_orthogonal (h : bil (normal A) (normal A) ≠ 0) (ht : bil (axis A t) (axis A t) ≠ 0) :
    Orthogonal (deform A t) :=
  (reflection_orthogonal ht).comp ((reflection_orthogonal h).comp (extend_orthogonal A))

lemma deform_tau (h : bil (normal A) (normal A) ≠ 0) (s : ℝ) (u : Space) :
    tau (deform A (height s) u) = deform A (height s) (tau u) := by
  rw [deform,LinearMap.comp_apply,LinearMap.comp_apply,tau_reflection _ (axis_tau ..),transverse_tau h]

lemma deform_end (h : bil (normal A) (normal A) ≠ 0) : deform A 1 = extend A := by
  apply LinearMap.ext
  intro u
  simp only [deform,LinearMap.comp_apply,transverse,
    show axis A 1 = normal A by simp [axis],twice h]

lemma normal_one : bil (normal 1) (normal 1) ≠ 0 := by
  simp [normal,unitTime,bil]

lemma axis_one (t : ℂ) : axis 1 t = normal 1 := by
  have h : normal 1 0 • unitTime = normal 1 := by
    simp [normal,show unitTime 0 = 1 from rfl,add_smul]
  rw [axis,h,sub_self,smul_zero,add_zero]

lemma deform_one (t : ℂ) (u : Space) : deform 1 t u = u := by
  simp only [deform,transverse,LinearMap.comp_apply,axis_one,twice normal_one,extend_one]

end
end ConformalQFT.Spacetime.Projective
