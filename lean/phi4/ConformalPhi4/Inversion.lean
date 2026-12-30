/-
第 6.3 节的代数部分：关于单位球面的反演 `J`，以及两条恒等式
  (1)  J (J (x + e) - e) + e = R_e (J x)            （|e| = 1）
  (2)  J (J w + a) = |a|⁻² R_a (J (w + J a)) + J a    （a ≠ 0）
其中 `R_a` 是关于 `a` 的正交补的反射。
(1) 把反演写成“平移 ∘ 特殊共形 ∘ 平移 ∘ 反射”，(2) 用于 Möbius 群的标准形。
-/
import Mathlib.Geometry.Euclidean.Inversion.Calculus

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 反演 `J x = x / |x|²`（`J 0 = 0` 是约定值）。 -/
noncomputable def J (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

@[simp] lemma J_zero : J (0 : E) = 0 := by simp [J]

lemma J_eq_inversion (x : E) : J x = EuclideanGeometry.inversion (0 : E) 1 x := by
  simp [J, EuclideanGeometry.inversion, dist_eq_norm]

lemma norm_J (x : E) : ‖J x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [J, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

lemma J_ne_zero {x : E} (hx : x ≠ 0) : J x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_J]
  exact inv_ne_zero (norm_ne_zero_iff.2 hx)

@[simp] lemma J_eq_zero {x : E} : J x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => J_ne_zero hx h, fun h => by simp [h]⟩

@[simp] lemma J_J (x : E) : J (J x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have : J (J x) = (‖J x‖ ^ 2)⁻¹ • (‖x‖ ^ 2)⁻¹ • x := rfl
    rw [this, norm_J, smul_smul]
    have h2 : ((‖x‖⁻¹ ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹) = 1 := by field_simp
    rw [h2, one_smul]

lemma J_injective : Function.Injective (J : E → E) :=
  fun x y h => by rw [← J_J x, h, J_J]

lemma J_smul (r : ℝ) (x : E) : J (r • x) = r⁻¹ • J x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [J, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  field_simp

lemma J_map (A : E ≃ₗᵢ[ℝ] E) (x : E) : J (A x) = A (J x) := by
  simp [J]

/-- 关于 `a` 的正交补的反射，`R_a u = u - 2⟨a,u⟩/|a|² a`。 -/
noncomputable def refl (a : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ a)ᗮ.reflection

lemma refl_apply (a u : E) : refl a u = u - (2 * (⟪a, u⟫ / ‖a‖ ^ 2)) • a := by
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [two_smul, ← add_smul, ← two_mul]
  abel

/-- `|y - |y|² e|² = |y|² |y - e|²`，其中 `|e| = 1`。 -/
lemma norm_sq_sub_smul (y e : E) (he : ‖e‖ = 1) :
    ‖y - (‖y‖ ^ 2) • e‖ ^ 2 = ‖y‖ ^ 2 * ‖y - e‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, he]
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, mul_one]
  ring

lemma J_sub_eq (y e : E) (hy : y ≠ 0) :
    J y - e = (‖y‖ ^ 2)⁻¹ • (y - (‖y‖ ^ 2) • e) := by
  have h : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul, J]

/-- `|J (x+e) - e| = |x| / |x+e|`。 -/
lemma norm_J_add_sub (x e : E) (he : ‖e‖ = 1) (hy : x + e ≠ 0) :
    ‖J (x + e) - e‖ = ‖x‖ / ‖x + e‖ := by
  have hN : ‖x + e‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h2 : ‖J (x + e) - e‖ ^ 2 = (‖x‖ / ‖x + e‖) ^ 2 := by
    rw [J_sub_eq _ _ hy, norm_smul, mul_pow, norm_sq_sub_smul _ _ he, add_sub_cancel_right]
    simp only [norm_inv, norm_pow, norm_norm]
    field_simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h2

/-- 恒等式 (1)：`J (J (x + e) - e) + e = R_e (J x)`。 -/
lemma J_conj_translation (x e : E) (he : ‖e‖ = 1) (hx : x ≠ 0) (hy : x + e ≠ 0) :
    J (J (x + e) - e) + e = refl e (J x) := by
  have hN : ‖x + e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
  have hM : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have hrel : ‖x + e‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪e, x⟫ + 1 := by
    rw [norm_add_sq_real, he, real_inner_comm]; ring
  have h1 : J (J (x + e) - e) = (‖x‖ ^ 2)⁻¹ • (x + e - (‖x + e‖ ^ 2) • e) := by
    have : J (J (x + e) - e) = (‖J (x + e) - e‖ ^ 2)⁻¹ • (J (x + e) - e) := rfl
    rw [this, norm_J_add_sub x e he hy, J_sub_eq _ _ hy, smul_smul]
    congr 1
    field_simp
  rw [h1, refl_apply, he, J, inner_smul_right, hrel]
  have : e = (‖x‖ ^ 2)⁻¹ • (‖x‖ ^ 2) • e := by rw [smul_smul, inv_mul_cancel₀ hM, one_smul]
  nth_rewrite 4 [this]
  module

/-- 恒等式 (2)：`J (J w + a) = |a|⁻² R_a (J (w + J a)) + J a`，`w ≠ 0`，`a ≠ 0`，`w + J a ≠ 0`。 -/
lemma J_translation_J (w a : E) (hw : w ≠ 0) (ha : a ≠ 0) (hu : w + J a ≠ 0) :
    J (J w + a) = (‖a‖ ^ 2)⁻¹ • refl a (J (w + J a)) + J a := by
  have hW : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hw)
  have hA : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ha)
  have hU : ‖w + J a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hu)
  have hrel : ‖a‖ ^ 2 * ‖w + J a‖ ^ 2 = ‖a‖ ^ 2 * ‖w‖ ^ 2 + 2 * ⟪a, w⟫ + 1 := by
    rw [norm_add_sq_real, norm_J, J, inner_smul_right, real_inner_comm]
    field_simp
  have hnum : J w + a = (‖w‖ ^ 2)⁻¹ • (w + (‖w‖ ^ 2) • a) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hW, one_smul, J]
  have hn : ‖w + (‖w‖ ^ 2) • a‖ ^ 2 = ‖w‖ ^ 2 * (‖a‖ ^ 2 * ‖w + J a‖ ^ 2) := by
    rw [hrel, norm_add_sq_real, inner_smul_right, norm_smul, real_inner_comm]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    ring
  have h1 : J (J w + a) = (‖a‖ ^ 2 * ‖w + J a‖ ^ 2)⁻¹ • (w + (‖w‖ ^ 2) • a) := by
    have : J (J w + a) = (‖J w + a‖ ^ 2)⁻¹ • (J w + a) := rfl
    rw [this, hnum, norm_smul, mul_pow, hn, smul_smul]
    simp only [norm_inv, norm_pow, norm_norm]
    congr 1
    field_simp
  have hinner : ⟪a, w + J a⟫ = ⟪a, w⟫ + 1 := by
    rw [inner_add_right, J, inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hA]
  have hJu : J (w + J a) = (‖w + J a‖ ^ 2)⁻¹ • (w + J a) := rfl
  have hw2 : ‖w‖ ^ 2 = ‖w + J a‖ ^ 2 - (2 * ⟪a, w⟫ + 1) / ‖a‖ ^ 2 := by
    field_simp; linarith
  rw [h1, refl_apply, hJu, inner_smul_right, hinner]
  have hJa : J a = (‖a‖ ^ 2)⁻¹ • a := rfl
  generalize hN : ‖w + J a‖ ^ 2 = N at *
  rw [hJa, hw2]
  match_scalars <;> field_simp <;> ring

end ConformalPhi4
