import ConformalQFT.RadialDefinitions
import ConformalQFT.Schur

/-! The Cayley transformation transfers positive-time matrix positivity to
the radial kernel for point insertions. -/

namespace ConformalQFT.Radial
open MeasureTheory Matrix ConformalPhi4
open scoped ComplexOrder InnerProductSpace
noncomputable section

namespace Cayley

def e : R3 := timePlane.normal

lemma norm_e : ‖e‖ = 1 := timePlane.unit

private lemma inv_e : J e = e := by simp [J, norm_e]

private lemma reflect_e : ConformalPhi4.refl e e = -e :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg e

/-- The ball-to-half-space chart, used away from its pole `-e`. -/
def chart (x : R3) := J (x + e) - (1/2 : ℝ) • e

lemma injective : Function.Injective chart := by
  intro x y h
  exact add_right_cancel (J_injective (sub_left_injective h))

private lemma avoid {x : R3} (hx : ‖x‖ ≠ 1) : x ≠ -e := by
  rintro rfl
  exact hx ((norm_neg _).trans norm_e)

private lemma shift_ne {x : R3} (hx : ‖x‖ < 1) : x + e ≠ 0 := by
  rw [← sub_neg_eq_add]
  exact sub_ne_zero.mpr (avoid hx.ne)

private lemma outside {x : R3} (hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1) : 1 < ‖J x‖ := by
  rw [norm_J]
  exact (one_lt_inv₀ hx.1).mpr hx.2

lemma positive {x : R3} (hx : ‖x‖ < 1) : 0 < chart x 0 := by
  have hden : 0 < ‖x + e‖ ^ 2 := pow_pos (norm_pos_iff.mpr (shift_ne hx)) _
  have hsq : ‖x + e‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪e, x⟫_ℝ + 1 := by
    rw [norm_add_sq_real, norm_e, real_inner_comm]
    ring
  have h : 0 < ⟪e, chart x⟫_ℝ := by
    rw [chart, inner_sub_right, J, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, real_inner_self_eq_norm_sq, norm_e, sub_pos, lt_inv_mul_iff₀ hden]
    nlinarith [norm_nonneg x]
  simpa only [e, timePlane, EuclideanSpace.inner_single_left, map_one, one_mul] using h

private lemma inv_shift {x : R3} (hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1) :
    J (J x + e) = ConformalPhi4.refl e (J (x + e) - e) := by
  have he : e ≠ 0 := norm_ne_zero_iff.mp (norm_e.trans_ne one_ne_zero)
  have h := J_translation_J x e (norm_pos_iff.mp hx.1) he (by
    rw [inv_e]
    exact shift_ne hx.2)
  rw [norm_e, one_pow, inv_one, one_smul, inv_e] at h
  rw [h, map_sub, reflect_e, sub_neg_eq_add]

lemma intertwine {x : R3} (hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1) :
    chart (J x) = timePlane.θ (chart x) := by
  have hθ (y : R3) : timePlane.θ y = ConformalPhi4.refl e y := by
    rw [Plane.θ, Plane.shift, show timePlane.offset = 0 from rfl, mul_zero, zero_smul, add_zero]
    rfl
  rw [hθ, chart, chart, inv_shift hx, map_sub, map_sub, map_smul, reflect_e]
  module

/-- The extra radial weight at an inverted point cancels the change in its
distance from the pole. -/
private lemma pole_distance {x : R3} (hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖x‖ * ‖J x + e‖ = ‖x + e‖ := by
  have h : ‖J x + e‖⁻¹ = ‖x‖ / ‖x + e‖ := by
    rw [← norm_J, inv_shift hx, LinearIsometryEquiv.norm_map, norm_J_add_sub _ _ norm_e (shift_ne hx.2)]
  have h₁ := norm_ne_zero_iff.mpr (shift_ne hx.2)
  have h₂ : ‖J x + e‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.mpr (avoid (outside hx).ne'))
  field_simp at h
  simpa only [mul_comm] using h.symm

private def translation (a : R3) := extPerm (IsometryEquiv.addRight a).toEquiv

private lemma translation_mem (a : R3) : translation a ∈ Mobius R3 :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨IsometryEquiv.addRight a, rfl⟩))

private def perm := translation (-((1/2 : ℝ) • e)) * invPerm * translation e

private lemma perm_mem : perm ∈ Mobius R3 :=
  (Mobius R3).mul_mem ((Mobius R3).mul_mem (translation_mem _)
    (Subgroup.subset_closure (Or.inr rfl))) (translation_mem _)

private lemma perm_apply (x : R3) (hx : x ≠ -e) :
    perm x = (chart x : OnePoint R3) := by
  have hx' : x + e ≠ 0 := by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hx
  rw [perm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, translation, translation, extPerm_coe,
    invPerm_apply]
  change extPerm _ (ConformalPhi4.invFun ((x + e : R3) : OnePoint R3)) = _
  rw [invFun_coe hx', extPerm_coe, chart, sub_eq_add_neg]
  rfl

private lemma jacobian (Δ : ℝ) (x : R3) (hx : x ≠ -e) :
    absJac perm x ^ (Δ / Module.finrank ℝ R3) = ‖x + e‖ ^ (-2*Δ) := by
  have h (z : R3) (hz : z ≠ -e) : perm z =
      ((1 : ℝ) • LinearIsometryEquiv.refl ℝ R3 (J (z - -e)) + -((1/2 : ℝ) • e) : R3) := by
    rw [perm_apply z hz, chart, sub_neg_eq_add, one_smul, sub_eq_add_neg]
    rfl
  have hd : (Module.finrank ℝ R3 : ℝ) ≠ 0 := by simp [R3]
  rw [absJac_inv zero_lt_one h hx, one_mul, sub_neg_eq_add, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hd, ← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

def weight (Δ : ℝ) (x : Tuple) := ∏ i, ‖x.x i + e‖ ^ (-2*Δ)

private lemma reflected_weight (Δ : ℝ) (x : Tuple) :
    (∏ i, ‖x.x i‖ ^ (-2*Δ)) * (∏ i, absJac perm (J (x.x i)) ^ (Δ / Module.finrank ℝ R3)) =
      weight Δ x := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [jacobian Δ _ (avoid (outside (x.inside i)).ne'),
    ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), pole_distance (x.inside i)]

lemma kernel_transform {S : Moments} {Δ : ℝ} (hc : GloballyConformal Δ S) (x y : Tuple) :
    kernel Δ S x y = weight Δ x *
      S (x.n + y.n) (Fin.append (timePlane.θ ∘ (chart ∘ x.x)) (chart ∘ y.x)) * weight Δ y := by
  have hd : Function.Injective (Fin.append (J ∘ x.x) y.x) := by
    refine Fin.append_injective_iff.mpr ⟨J_injective.comp x.distinct, y.distinct, fun i j he => ?_⟩
    exact (lt_trans (y.inside j).2 (outside (x.inside i))).ne (congrArg norm he.symm)
  have hz (i : Fin (x.n + y.n)) :
      perm (Fin.append (J ∘ x.x) y.x i : R3) =
        ((Fin.append (timePlane.θ ∘ (chart ∘ x.x)) (chart ∘ y.x) i : R3) : OnePoint R3) := by
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, Function.comp_apply]
      rw [perm_apply _ (avoid (outside (x.inside i)).ne'), intertwine (x.inside i)]
    | right j =>
      simp only [Fin.append_right, Function.comp_apply]
      exact perm_apply _ (avoid (y.inside j).2.ne)
  have h := hc _ perm perm_mem _ _ hd hz
  have hR : (∏ j, absJac perm (y.x j) ^ (Δ / Module.finrank ℝ R3)) = weight Δ y :=
    Finset.prod_congr rfl fun j _ => jacobian Δ _ (avoid (y.inside j).2.ne)
  rw [kernel, h, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  rw [hR, ← mul_assoc, ← mul_assoc, reflected_weight]
  ring

end Cayley

/-- Positive-time configurations give positive radial Gram matrices by a
diagonal congruence. Tuples of length zero have weight one. -/
theorem kernel_positive {S : Moments} {Δ : ℝ} (hc : GloballyConformal Δ S)
    (hp : ∀ (k : ℕ) (n : Fin k → ℕ) (x : ∀ i, Fin (n i) → R3),
      (∀ i, x i ∈ Conf (Fin (n i)) R3) → (∀ i, positiveTimes (x i)) →
      (Matrix.of fun i j => (S (n i + n j) (Fin.append (timePlane.θ ∘ x i) (x j)) : ℂ)).PosSemidef)
    (k : ℕ) (x : Fin k → Tuple) :
    (Matrix.of fun i j => (kernel Δ S (x i) (x j) : ℂ)).PosSemidef := by
  have h := hp k (fun i => (x i).n) (fun i => Cayley.chart ∘ (x i).x)
    (fun i => Cayley.injective.comp (x i).distinct)
    (fun i j => Cayley.positive ((x i).inside j).2)
  let d := fun i => (Cayley.weight Δ (x i) : ℂ)
  convert h.mul_mul_conjTranspose_same (Matrix.diagonal d) using 1
  ext i j
  simp only [of_apply, Cayley.kernel_transform hc, Complex.ofReal_mul, diagonal_conjTranspose,
    mul_diagonal, diagonal_mul, Pi.star_apply, d, Complex.star_def, Complex.conj_ofReal]

end
end ConformalQFT.Radial
