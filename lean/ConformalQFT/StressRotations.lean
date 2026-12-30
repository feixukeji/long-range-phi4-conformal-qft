import ConformalQFT.StressDecay
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! An axial quarter turn interchanges two diagonal entries and negates
the corresponding off-diagonal entry of a symmetric invariant tensor. -/
open Set
open scoped InnerProductSpace
namespace ConformalQFT.Stress
open ConformalPhi4 Radial
noncomputable section
set_option maxHeartbeats 1600000

variable {i j k : Fin 3} {x y : R3} {S : Moments} {Δ : ℝ} {T : Mixed}

@[simp] lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

lemma flip_fixed (h : i ≠ j) : refl (axis i) (axis j) = axis j := by
  rw [refl_apply]
  simp [axis,EuclideanSpace.inner_single_left,h]

lemma swap_fixed (h : i ≠ k) (h' : j ≠ k) :
    refl (axis i - axis j) (axis k) = axis k := by
  rw [refl_apply,inner_sub_left]
  simp [axis,EuclideanSpace.inner_single_left,h,h']

lemma flip_det (hx : x ≠ 0) : (refl x).toLinearEquiv.det = -1 := by
  rw [ConformalPhi4.refl,Submodule.linearEquiv_det_reflection,Submodule.orthogonal_orthogonal,
    finrank_span_singleton hx,pow_one]

lemma quarter_turn (h : i ≠ j) : ∃ A, octahedral A ∧
    A (axis i) = (1:ℝ) • axis j ∧ A (axis j) = (-1:ℝ) • axis i := by
  let A := (refl (axis i - axis j)).trans (refl (axis i))
  have he : refl (axis i-axis j) (axis i) = axis j :=
    Submodule.reflection_sub (by simp)
  have he' : refl (axis i-axis j) (axis j) = axis i :=
    congrArg (refl (axis i-axis j)) he.symm |>.trans (Submodule.reflection_reflection _ _)
  have hi : A (axis i) = axis j := by
    change ConformalPhi4.refl (axis i) (ConformalPhi4.refl (axis i-axis j) (axis i)) = axis j
    rw [he,flip_fixed h]
  have hj : A (axis j) = -axis i := by
    change ConformalPhi4.refl (axis i) (ConformalPhi4.refl (axis i-axis j) (axis j)) = -axis i
    rw [he',ConformalPhi4.refl,Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  have hz : axis i ≠ axis j := by
    intro hh
    have heq := congrArg (fun v : R3 => v i) hh
    simp [axis,h] at heq
  refine ⟨A,⟨?_,?_⟩,by simpa using hi,by simpa using hj⟩
  · rw [show A.toLinearEquiv = (refl (axis i - axis j)).toLinearEquiv.trans
        (refl (axis i)).toLinearEquiv from rfl,LinearEquiv.det_trans,
        flip_det (x := axis i) (by simp [axis]),flip_det (sub_ne_zero.mpr hz),neg_mul_neg,one_mul]
  · intro k
    by_cases hk : i = k
    · subst k
      exact ⟨j,1,abs_one,hi⟩
    by_cases hk' : j = k
    · subst k
      refine ⟨i,-1,by norm_num,?_⟩
      rw [show A (EuclideanSpace.single j 1) = _ from hj]
      ext l
      simp [axis,PiLp.single_apply]
      split <;> simp
    refine ⟨k,1,abs_one,?_⟩
    change ConformalPhi4.refl (axis i) (ConformalPhi4.refl (axis i-axis j) (axis k)) = axis k
    rw [swap_fixed hk hk',flip_fixed hk]

def average (T : Mixed) (x y : R3) (i j : Fin 3) := T x y i j + T (-x) (-y) i j

lemma separated.neg (h : separated x y) : separated (-x) (-y) :=
  ⟨neg_ne_zero.mpr h.1,neg_ne_zero.mpr h.2.1,fun he => h.2.2 (neg_injective he)⟩

lemma separated.scale (h : separated x y) {r : ℝ} (hr : 0 < r) :
    separated (r • x) (r • y) :=
  ⟨smul_ne_zero hr.ne' h.1,smul_ne_zero hr.ne' h.2.1,
    fun he => h.2.2 (smul_right_injective R3 hr.ne' he)⟩

lemma average_tensor (hT : TensorLaw Δ T) : TensorLaw Δ (average T) := by
  intro x y hs
  obtain ⟨hs₁,ht₁,hd₁,hr₁⟩ := hT _ _ hs
  obtain ⟨hs₂,ht₂,hd₂,hr₂⟩ := hT _ _ hs.neg
  unfold average
  refine ⟨fun i j => congrArg₂ (·+·) (hs₁ i j) (hs₂ i j),?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,ht₁,ht₂,add_zero]
  · intro r hr i j
    rw [← smul_neg,← smul_neg,hd₁ r hr,hd₂ r hr,mul_add]
  · intro A hA i j k l a b ha hb
    rw [← map_neg,← map_neg,mul_add,hr₁ A hA i j k l a b ha hb,hr₂ A hA i j k l a b ha hb]

lemma invariant_traceless (hT : TensorLaw Δ T) (hs : separated x y)
    (h : ∀ A, octahedral A → ∀ i j, T x y i j = T (A x) (A y) i j) :
    ∀ i j, T x y i j = 0 := by
  obtain ⟨hs',ht,_,hr⟩ := hT x y hs
  have eq (i j : Fin 3) : T x y i i = T x y j j := by
    by_cases hh : i = j
    · rw [hh]
    obtain ⟨A,hA,hi,_⟩ := quarter_turn hh
    rw [← hr A hA i i j j 1 1 hi hi,one_mul,one_mul,← h A hA]
  intro i j
  by_cases hij : i = j
  · subst j
    rw [Fin.sum_univ_three,eq 0 i,eq 1 i,eq 2 i] at ht
    linarith
  obtain ⟨A,hA,hi,hj⟩ := quarter_turn hij
  have he := hr A hA i j j i 1 (-1) hi hj
  rw [← h A hA,hs' j i] at he
  linarith

lemma reflected_average {x : Tuple} (hx : x.n = 2) (i j : Fin 3) :
    reflected Δ (average T) x i j =
      reflected Δ T x i j + reflected Δ T (rotate negation x) i j := by
  obtain ⟨n,x,hd,hi⟩ := x
  change n = 2 at hx
  subst n
  change (∏ k : Fin 2, ‖x k‖^(-2*Δ)) * average T (J (x 0)) (J (x 1)) i j =
    (∏ k : Fin 2, ‖x k‖^(-2*Δ)) * T (J (x 0)) (J (x 1)) i j +
    (∏ k : Fin 2, ‖-x k‖^(-2*Δ)) * T (J (negation (x 0))) (J (negation (x 1))) i j
  simp only [J_map,average,mul_add,norm_neg]
  rfl

lemma average_invariant (hS : Spectrum Δ S) (hT : TensorLaw Δ T) (hp : PositiveMixed Δ S T)
    (hs : separated x y) (A : R3 ≃ₗᵢ[ℝ] R3) (hA : octahedral A) (i j : Fin 3) :
    average T x y i j = average T (A x) (A y) i j := by
  let r := 1 + ‖J x‖ + ‖J y‖
  have hr : 0 < r := by unfold r; positivity
  have ht {u : R3} (hu : u ≠ 0) (h : ‖J u‖ < r) : ‖r⁻¹ • J u‖ ∈ Ioo (0:ℝ) 1 := by
    rw [norm_smul_of_nonneg (inv_pos.mpr hr).le]
    exact ⟨mul_pos (inv_pos.mpr hr) (norm_pos_iff.mpr (J_ne_zero hu)),
      by rw [inv_mul_lt_iff₀ hr,mul_one]; exact h⟩
  let a := r⁻¹ • J x
  let b := r⁻¹ • J y
  have ha : ‖a‖ ∈ Ioo (0:ℝ) 1 := ht hs.1 (by unfold r; linarith [norm_nonneg (J y)])
  have hb : ‖b‖ ∈ Ioo (0:ℝ) 1 := ht hs.2.1 (by unfold r; linarith [norm_nonneg (J x)])
  have hab : a ≠ b := fun he =>
    hs.2.2 (J_injective (smul_right_injective R3 (inv_pos.mpr hr).ne' he))
  let p : Tuple := ⟨2,![a,b],by
      intro k l he
      fin_cases k <;> fin_cases l
      · rfl
      · exact (hab he).elim
      · exact (hab he.symm).elim
      · rfl,
    by intro k; fin_cases k; exact ha; exact hb⟩
  have hv := invariant_sum hS hT hp p rfl A hA i j
  rw [← reflected_average (x := p) rfl,← reflected_average (x := rotate A p) rfl] at hv
  change (∏ k : Fin 2, ‖p.x k‖^(-2*Δ)) * average T (J a) (J b) i j =
    (∏ k : Fin 2, ‖A (p.x k)‖^(-2*Δ)) * average T (J (A a)) (J (A b)) i j at hv
  have hw : 0 < ∏ k : Fin 2, ‖p.x k‖^(-2*Δ) :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (p.inside k).1 _
  simp only [A.norm_map,J_map,a,b,J_smul,inv_inv,J_J,map_smul] at hv
  have hs' : separated (A x) (A y) :=
    ⟨by simpa using hs.1,by simpa using hs.2.1,fun he => hs.2.2 (A.injective he)⟩
  have hd := average_tensor hT
  rw [(hd _ _ hs).2.2.1 _ hr,(hd _ _ hs').2.2.1 _ hr] at hv
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr _).ne' (mul_left_cancel₀ hw.ne' hv)

theorem averaged_zero (hS : Spectrum Δ S) (hT : TensorLaw Δ T) (hp : PositiveMixed Δ S T) :
    ∀ x y, separated x y → ∀ i j, T x y i j + T (-x) (-y) i j = 0 :=
  fun _ _ hs => invariant_traceless (average_tensor hT) hs (average_invariant hS hT hp hs)

end
end ConformalQFT.Stress
