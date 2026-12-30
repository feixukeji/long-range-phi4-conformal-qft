import ConformalQFT.RadialGapSpace

/-! A test for spatial invariance. For an inversion-even coefficient it
suffices to kill two-coordinate differences in every orthogonal frame.
This allows one to use coordinate symmetries of the blocking grid. -/

namespace ConformalQFT.Radial
open MeasureTheory Set Filter Topology ConformalPhi4
open scoped InnerProductSpace
noncomputable section

abbrev mirror (i : Fin 3) := BMS.reflectCoordIso i
abbrev turn := LinearIsometryEquiv.neg (E := R3) ℝ

lemma rotate_mul (A B : R3 ≃ₗᵢ[ℝ] R3) (x : Tuple) :
    rotate (A * B) x = rotate A (rotate B x) := rfl

lemma rotate_one (x : Tuple) : rotate 1 x = x := rfl

lemma rotate_turn (A : R3 ≃ₗᵢ[ℝ] R3) (x : Tuple) :
    rotate A (rotate turn x) = rotate turn (rotate A x) := by
  have h : A * turn = turn * A := LinearIsometryEquiv.ext fun v => map_neg A v
  rw [← rotate_mul, h, rotate_mul]

lemma turn_turn (x : Tuple) : rotate turn (rotate turn x) = x := by
  have h : turn * turn = 1 := LinearIsometryEquiv.ext fun v => neg_neg v
  rw [← rotate_mul, h, rotate_one]

lemma mirror_twice (i : Fin 3) (x : Tuple) :
    rotate (mirror i) (rotate (mirror i) x) = x := by
  have h : mirror i * mirror i = 1 := by
    ext v j
    change (if j = i then -(if j = i then -v j else v j) else
      (if j = i then -v j else v j)) = v j
    split <;> simp_all
  rw [← rotate_mul, h, rotate_one]

private lemma last_two (x : Tuple) :
    rotate (mirror 1) (rotate (mirror 2) x) = rotate turn (rotate (mirror 0) x) := by
  have he : mirror 1 * mirror 2 = turn * mirror 0 := by
    ext v j
    change (if j = 1 then -(if j = 2 then -v j else v j) else
      (if j = 2 then -v j else v j)) = -(if j = 0 then -v j else v j)
    fin_cases j <;> simp
  rw [← rotate_mul, he, rotate_mul]

private lemma first_mirror (f : Tuple → ℂ) (h : ∀ x, f (rotate turn x) = f x)
    (hd : ∀ j : Fin 3, j ≠ 0 → ∀ x, f x - f (rotate (mirror 0) x) =
      f (rotate (mirror j) x) - f (rotate (mirror 0) (rotate (mirror j) x))) (x : Tuple) :
    f (rotate (mirror 0) x) = f x := by
  have e := (hd 2 (by decide) x).trans (hd 1 (by decide) (rotate (mirror 2) x))
  rw [last_two, rotate_turn, h, h, mirror_twice] at e
  linear_combination -e / 2

private lemma mirror_eq : mirror 0 = refl (EuclideanSpace.single 0 1 : R3) := by
  ext v j
  rw [refl_apply]
  change (if j = 0 then -v j else v j) = _
  by_cases hj : j = 0
  · subst j
    simp [EuclideanSpace.inner_single_left]
    ring
  · simp [hj, EuclideanSpace.inner_single_left]

private lemma conjugate_mirror (b : R3) (hb : b ≠ 0) :
    ∃ A : R3 ≃ₗᵢ[ℝ] R3, ∀ x, A (mirror 0 x) = refl b (A x) := by
  let a : R3 := EuclideanSpace.single 0 1
  let u := ‖b‖⁻¹ • b
  have hu : ‖a‖ = ‖u‖ := by
    rw [show ‖a‖ = 1 by simp [a], show u = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hb)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  let A := refl (a-u)
  have ha : A a = u := Submodule.reflection_sub hu
  have he : refl u = refl b := congrArg (fun W : Submodule ℝ R3 => Wᗮ.reflection)
    (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (norm_ne_zero_iff.mpr hb))) b)
  refine ⟨A, fun x => ?_⟩
  rw [mirror_eq, ← he, ← ha, refl_apply a x, refl_apply (A a) (A x), A.inner_map_map,
    A.norm_map, map_sub, map_smul]

theorem invariant_of_differences (f : Tuple → ℂ) (h : ∀ x, f (rotate turn x) = f x)
    (hd : ∀ A : R3 ≃ₗᵢ[ℝ] R3, ∀ j : Fin 3, j ≠ 0 → ∀ x,
      f (rotate A x) - f (rotate A (rotate (mirror 0) x)) =
      f (rotate A (rotate (mirror j) x)) -
        f (rotate A (rotate (mirror 0) (rotate (mirror j) x)))) :
    ∀ A : R3 ≃ₗᵢ[ℝ] R3, ∀ x, f (rotate A x) = f x := by
  have h₁ (A : R3 ≃ₗᵢ[ℝ] R3) := first_mirror (fun x => f (rotate A x))
    (fun x => by rw [rotate_turn, h]) (hd A)
  have h₂ (b : R3) (x : Tuple) : f (rotate (refl b) x) = f x := by
    by_cases hb : b = 0
    · have he : refl b = 1 := by
        ext v
        simp [hb, refl_apply]
      rw [he, rotate_one]
    obtain ⟨A, hA⟩ := conjugate_mirror b hb
    have he : A * mirror 0 = refl b * A := LinearIsometryEquiv.ext hA
    have h' := h₁ A (rotate A⁻¹ x)
    rw [← rotate_mul, he, rotate_mul, ← rotate_mul A A⁻¹, mul_inv_cancel, rotate_one] at h'
    exact h'
  intro A
  obtain ⟨l, -, rfl⟩ := A.reflections_generate_dim
  induction l with
  | nil => exact fun x => rfl
  | cons b l ih =>
    intro x
    rw [List.map_cons, List.prod_cons, rotate_mul]
    exact (h₂ b _).trans (ih x)

end
end ConformalQFT.Radial
