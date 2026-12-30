/-
Möbius 群（[1] 第 5 页的定义：`ℝ^d ∪ {∞}` 上由等距、伸缩与单位球面反演生成的变换群）
与标准形：每个元素或是相似变换，或是 `相似 ∘ J ∘ 平移`，其中平移把极点移到原点。
标准形使分解的中间像自动避开 `∞`，因此不需要文稿定理 6.4 的道路连通论证。
-/
import ConformalPhi4.Inversion
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam

open scoped RealInnerProductSpace
open OnePoint

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 把 `E` 上的双射延拓到 `OnePoint E`，`∞ ↦ ∞`。 -/
def extPerm (g : Equiv.Perm E) : Equiv.Perm (OnePoint E) where
  toFun := OnePoint.map g
  invFun := OnePoint.map g.symm
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

@[simp] lemma extPerm_coe (g : Equiv.Perm E) (x : E) : extPerm g (x : OnePoint E) = (g x : E) := rfl
@[simp] lemma extPerm_infty (g : Equiv.Perm E) : extPerm g ∞ = ∞ := rfl

lemma extPerm_inv (g : Equiv.Perm E) : (extPerm g)⁻¹ = extPerm g⁻¹ := rfl

open Classical in
/-- 反演在 `OnePoint E` 上的延拓：`0 ↔ ∞`。 -/
noncomputable def invFun (z : OnePoint E) : OnePoint E :=
  z.elim ((0 : E) : OnePoint E) fun x => if x = 0 then ∞ else ((J x : E) : OnePoint E)

@[simp] lemma invFun_infty : invFun (∞ : OnePoint E) = ((0 : E) : OnePoint E) := rfl
@[simp] lemma invFun_zero : invFun ((0 : E) : OnePoint E) = ∞ := by simp [invFun]
lemma invFun_coe {x : E} (hx : x ≠ 0) : invFun (x : OnePoint E) = ((J x : E) : OnePoint E) := by
  simp [invFun, hx]

lemma invFun_involutive : Function.Involutive (invFun : OnePoint E → OnePoint E) := by
  intro z
  cases z with
  | infty => simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [invFun_coe hx, invFun_coe (J_ne_zero hx), J_J]

noncomputable def invPerm : Equiv.Perm (OnePoint E) := invFun_involutive.toPerm

@[simp] lemma invPerm_apply (z : OnePoint E) : invPerm z = invFun z := rfl

/-- 伸缩 `x ↦ r x`。 -/
noncomputable def dilation (r : ℝ) (hr : r ≠ 0) : Equiv.Perm E where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]

variable (E) in
/-- **Möbius 群**，按 [1] 的定义由等距、正伸缩与反演生成。 -/
def Mobius : Subgroup (Equiv.Perm (OnePoint E)) :=
  Subgroup.closure
    ({g | ∃ φ : E ≃ᵢ E, g = extPerm φ.toEquiv} ∪
     {g | ∃ (r : ℝ) (hr : 0 < r), g = extPerm (dilation r hr.ne')} ∪ {invPerm})

/-- 标准形。 -/
inductive NormalForm (f : Equiv.Perm (OnePoint E)) : Prop
  /-- 相似变换 -/
  | sim (r : ℝ) (hr : 0 < r) (A : E ≃ₗᵢ[ℝ] E) (a : E) (hinf : f ∞ = ∞)
      (h : ∀ x : E, f x = ((r • A x + a : E) : OnePoint E))
  /-- 相似变换 ∘ 反演 ∘ 平移；`p` 是极点 -/
  | inv (r : ℝ) (hr : 0 < r) (A : E ≃ₗᵢ[ℝ] E) (a p : E) (hinf : f ∞ = (a : OnePoint E))
      (hp : f p = ∞) (h : ∀ x : E, x ≠ p → f x = ((r • A (J (x - p)) + a : E) : OnePoint E))

lemma NormalForm.one : NormalForm (1 : Equiv.Perm (OnePoint E)) :=
  .sim 1 one_pos (LinearIsometryEquiv.refl ℝ E) 0 rfl fun x => by simp

lemma NormalForm.isometry_mul {f : Equiv.Perm (OnePoint E)} (hf : NormalForm f) (φ : E ≃ᵢ E) :
    NormalForm (extPerm φ.toEquiv * f) := by
  -- Mazur–Ulam：`φ x = B x + c`
  obtain ⟨B, c, hφ⟩ : ∃ (B : E ≃ₗᵢ[ℝ] E) (c : E), ∀ x, φ x = B x + c := by
    refine ⟨φ.toRealLinearIsometryEquiv, φ 0, fun x => ?_⟩
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  cases hf with
  | sim r hr A a hinf h =>
    refine .sim r hr (A.trans B) (B a + c) ?_ fun x => ?_
    · simp [hinf]
    · simp [h, hφ, add_assoc]
  | inv r hr A a p hinf hp h =>
    refine .inv r hr (A.trans B) (B a + c) p ?_ ?_ fun x hx => ?_
    · simp [hinf, hφ]
    · simp [hp]
    · simp [h x hx, hφ, add_assoc]

lemma NormalForm.dilation_mul {f : Equiv.Perm (OnePoint E)} (hf : NormalForm f) {s : ℝ}
    (hs : 0 < s) : NormalForm (extPerm (dilation s hs.ne') * f) := by
  cases hf with
  | sim r hr A a hinf h =>
    refine .sim (s * r) (by positivity) A (s • a) ?_ fun x => ?_
    · simp [hinf]
    · simp [h, dilation, smul_add, smul_smul]
  | inv r hr A a p hinf hp h =>
    refine .inv (s * r) (by positivity) A (s • a) p ?_ ?_ fun x hx => ?_
    · simp [hinf, dilation]
    · simp [hp]
    · simp [h x hx, dilation, smul_add, smul_smul]

lemma NormalForm.inversion_mul {f : Equiv.Perm (OnePoint E)} (hf : NormalForm f) :
    NormalForm (invPerm * f) := by
  cases hf with
  | sim r hr A a hinf h =>
    -- `J (r A x + a) = r⁻¹ A J (x - p)`，`p = - r⁻¹ A⁻¹ a`
    set p : E := -(r⁻¹ • A.symm a) with hp
    have key : ∀ x, r • A x + a = r • A (x - p) := by
      intro x
      simp [hp, smul_smul, hr.ne']
    refine .inv r⁻¹ (by positivity) A 0 p ?_ ?_ fun x hx => ?_
    · simp [hinf]
    · simp [h, key]
    · have hne : r • A (x - p) ≠ 0 :=
        smul_ne_zero hr.ne' fun h0 => hx (sub_eq_zero.1 ((A.map_eq_zero_iff).1 h0))
      rw [Equiv.Perm.mul_apply, h, key, invPerm_apply, invFun_coe hne, J_smul, J_map, add_zero]
  | inv r hr A a p hinf hp h =>
    by_cases ha : a = 0
    · subst ha
      refine .sim r⁻¹ (by positivity) A (-(r⁻¹ • A p)) ?_ fun x => ?_
      · simp [hinf]
      · by_cases hx : x = p
        · subst hx; simp [hp]
        · have hne : r • A (J (x - p)) ≠ 0 := by
            simp [hr.ne', sub_ne_zero.2 hx]
          rw [Equiv.Perm.mul_apply, h x hx, add_zero, invPerm_apply, invFun_coe hne, J_smul, J_map,
            J_J, map_sub, smul_sub, sub_eq_add_neg]
    · -- `w = r⁻¹ A (x - p)`，`J (J w + a) = |a|⁻² R_a J (w + J a) + J a`
      set q : E := p - r • A.symm (J a) with hq
      have hw : ∀ x, r • A (J (x - p)) = J (r⁻¹ • A (x - p)) := by
        intro x; rw [J_smul, J_map, inv_inv]
      have hu : ∀ x, r⁻¹ • A (x - p) + J a = r⁻¹ • A (x - q) := by
        intro x
        simp [hq, smul_sub, smul_smul, hr.ne']
        abel
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      refine .inv ((‖a‖ ^ 2)⁻¹ * r) (by positivity) (A.trans (refl a)) (J a) q ?_ ?_
        fun x hx => ?_
      · simp [hinf, invFun_coe ha]
      · have hqp : q ≠ p := by
          simp [hq, hr.ne', ha]
        have h0 : r • A (J (q - p)) + a = 0 := by
          rw [hw]
          have : r⁻¹ • A (q - p) = -(J a) := by
            have := hu q; simp only [sub_self, map_zero, smul_zero] at this
            exact eq_neg_of_add_eq_zero_left this
          rw [this]
          have hneg : J (-(J a)) = - a := by
            have := J_smul (-1) (J a)
            simpa using this
          rw [hneg]; simp
        rw [Equiv.Perm.mul_apply, h q hqp, h0]; simp
      · by_cases hxp : x = p
        · -- 此时 `f x = ∞ ↦ 0`
          subst hxp
          have e1 : x - q = r • A.symm (J a) := by simp [hq]
          have e2 : J (x - q) = r⁻¹ • A.symm a := by
            rw [e1, J_smul, J_map, J_J]
          rw [Equiv.Perm.mul_apply, hp, invPerm_apply, invFun_infty, e2]
          congr 1
          have : refl a a = -a := by
            rw [refl]; exact Submodule.reflection_orthogonalComplement_singleton_eq_neg a
          simp [smul_smul, this, J, hr.ne']
        · have hw0 : r⁻¹ • A (x - p) ≠ 0 :=
            smul_ne_zero (inv_ne_zero hr.ne') fun h0 => hxp (sub_eq_zero.1 ((A.map_eq_zero_iff).1 h0))
          have hu0 : r⁻¹ • A (x - p) + J a ≠ 0 := by
            rw [hu]
            exact smul_ne_zero (inv_ne_zero hr.ne') fun h0 =>
              hx (sub_eq_zero.1 ((A.map_eq_zero_iff).1 h0))
          have hne : r • A (J (x - p)) + a ≠ 0 := by
            rw [hw]
            intro h0
            have h1 : J (r⁻¹ • A (x - p)) = -a := eq_neg_of_add_eq_zero_left h0
            have h2 : r⁻¹ • A (x - p) = -(J a) := by
              rw [← J_J (r⁻¹ • A (x - p)), h1]
              have := J_smul (-1) a
              simpa using this
            exact hu0 (by rw [h2]; simp)
          rw [Equiv.Perm.mul_apply, h x hxp, invPerm_apply, invFun_coe hne, hw,
            J_translation_J _ _ hw0 ha hu0, hu, J_smul, J_map, inv_inv]
          simp [smul_smul]

/-- 每个 Möbius 变换都有标准形。 -/
theorem Mobius.normalForm {f : Equiv.Perm (OnePoint E)} (hf : f ∈ Mobius E) : NormalForm f := by
  induction hf using Subgroup.closure_induction_left with
  | one => exact .one
  | mul_left g hg f _ ih =>
    rcases hg with (⟨φ, rfl⟩ | ⟨r, hr, rfl⟩) | hg
    · exact ih.isometry_mul φ
    · exact ih.dilation_mul hr
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact ih.inversion_mul
  | inv_mul_cancel g hg f _ ih =>
    rcases hg with (⟨φ, rfl⟩ | ⟨r, hr, rfl⟩) | hg
    · exact ih.isometry_mul φ.symm
    · have : (extPerm (dilation r hr.ne') : Equiv.Perm (OnePoint E))⁻¹
          = extPerm (dilation r⁻¹ (inv_pos.2 hr).ne') := by
        rw [extPerm_inv]; congr 1; ext x; rfl
      rw [this]; exact ih.dilation_mul (inv_pos.2 hr)
    · rw [Set.mem_singleton_iff] at hg; subst hg
      have : (invPerm : Equiv.Perm (OnePoint E))⁻¹ = invPerm := by ext z; rfl
      rw [this]; exact ih.inversion_mul

end ConformalPhi4
