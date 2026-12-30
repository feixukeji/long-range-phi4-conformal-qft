import ConformalQFT.WightmanPatchLimit

/-! Dividing the imaginary part of a real projective map by the
height. The secant formula extends this quotient continuously through
height zero on every compact patch avoiding the pole. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ComplexConjugate
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {A : Motion} {n : ℕ} {t : ℝ} {x : Sites n}

@[fun_prop] lemma cont_mirror : Continuous mirror :=
  continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

lemma imag_mirror (z : TubePoint) : imag (mirror z) = -imag z := by
  ext; simp [mirror,imag]

lemma real_embed (x : R3) : embed (realPt x) = realVec (sectionPoint x) := by
  funext i
  fin_cases i <;> simp [embed,realPt,sqr,realVec,sectionPoint,interval]

lemma real_denom (A : Motion) (x : R3) :
    denom (extend A) (realPt x) = (denominator A.val x : ℂ) := by
  rw [denom,real_embed,extend_real]; rfl

lemma real_act (A : Motion) (x : R3) :
    act (extend A) (realPt x) = realPt (chart A.val x) := by
  funext i
  rw [act,real_denom,real_embed,extend_real,realPt,chart]
  simp [realVec]

lemma plane_mirror (t : ℝ) (x : Sites n) (i : Fin n) :
    plane (height t) x i - mirror (plane (height t) x i) = (2*t) • timeStep (ticks i) := by
  rw [plane_height]
  funext j
  fin_cases j <;> simp [mirror,above,timeStep,wick,Complex.real_smul]
  ring

def normalHeight (A : Motion) (t : ℝ) (x : Sites n) : Points n := fun i =>
  secant (extend A) (mirror (plane (height t) x i)) (plane (height t) x i) (timeStep (ticks i))

lemma height_image (hv : valid (extend A) (plane (height t) x)) (i : Fin n) :
    imag (mapped (extend A) (plane (height t) x) i) = t • imag (normalHeight A t x i) := by
  have hm : denom (extend A) (mirror (plane (height t) x i)) ≠ 0 := by
    rw [denom_mirror]
    exact (map_ne_zero _).mpr (pos_ne (hv i))
  have h := congrArg imag (act_diff hm (pos_ne (hv i)) (plane_mirror t x i))
  rw [act_mirror,imag_sub,imag_mirror,sub_neg_eq_add,← two_smul ℝ,imag_smul,mul_smul] at h
  exact smul_right_injective R3 (by norm_num : (2:ℝ) ≠ 0) h

lemma normalHeight_id (t : ℝ) (x : Sites n) :
    normalHeight 1 t x = plane (height 1) (0 : Sites n) := by
  rw [plane_height]
  funext i
  rw [normalHeight,secant_id,mul_one]
  funext j
  fin_cases j <;> simp [timeStep,wick,above]

lemma normalHeight_cont (t : ℝ) (x : Sites n) :
    ContinuousAt (fun q : Motion × ℝ × Sites n => normalHeight q.1 q.2.1 q.2.2) (1,t,x) := by
  refine continuousAt_pi.mpr fun i => ?_
  have h : Continuous (fun q : Motion × ℝ × Sites n => plane (height q.2.1) q.2.2 i) :=
    (continuous_apply i).comp (verticalPoint_cont.comp continuous_snd)
  exact (joint_motion continuousAt_fst).diff (cont_mirror.comp h) h continuous_const
    (by simp) (by simp)

lemma height_uniform (K : Set (Sites n)) (hK : IsCompact K) :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K,
      valid (extend A) (plane (height t) x) ∧ normalHeight A t x ∈ buffer n (1/4) := by
  have h : ∀ᶠ A in 𝓝 (1:Motion), ∀ q ∈ Icc (0:ℝ) 1 ×ˢ K,
      valid (extend A) (verticalPoint q) ∧ normalHeight A q.1 q.2 ∈ buffer n (1/4) := by
    refine (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually fun q _ => ?_
    have hv : ∀ᶠ y : Motion × ℝ × Sites n in 𝓝 (1,q), valid (extend y.1) (verticalPoint y.2) := by
      refine eventually_all.mpr fun i => ?_
      have hd := (joint_motion (continuousAt_fst (p := ((1:Motion),q)))).den
        (((continuous_apply i).comp (verticalPoint_cont.comp continuous_snd)).continuousAt)
      exact ((Complex.continuous_re.tendsto _).comp hd.tendsto).eventually (lt_mem_nhds (by simp))
    have h₀ : normalHeight 1 q.1 q.2 ∈ buffer n (1/4) := by
      rw [normalHeight_id]
      exact plane_buffer _ (by simp) (by norm_num)
    exact hv.and ((normalHeight_cont q.1 q.2).eventually ((buffer_open _ _).mem_nhds h₀))
  exact h.mono fun _ h t ht x hx => h (t,x) ⟨ht,hx⟩

end
end ConformalQFT.Spacetime.Projective
