import ConformalQFT.MeshMixed

/-! Stability of tensor interpolation for signed coefficients. The zero
frequency fixes their sum, while the stencil bounds their absolute sum. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ConformalPhi4 Set Shell Filter Topology
open scoped SchwartzMap

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))

include hs hr in
lemma coeff_sum_one {d : ℝ} (hd : 0 < d) {x : R3} {E : Finset Site}
    (hx : ∀ z ∉ E, Mesh.coeff K d x z = 0) : ∑ z ∈ E, Mesh.coeff K d x z = 1 := by
  obtain ⟨_, _, h⟩ := wave_bounds hs hr
  have hz := ((h d hd 0).2 0 (by norm_num) x).2
  rw [norm_iteratedFDeriv_zero, norm_zero, pow_one, mul_zero, norm_le_zero_iff,
    Pi.sub_apply, sub_eq_zero] at hz
  rw [wave_sum hs, tsum_eq_sum (s := E) (fun z hze => by rw [hx z hze, Complex.ofReal_zero,
    zero_mul])] at hz
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simpa [oscillation] using hz

include hs hr in
lemma coeff_stability :
    ∃ M > (0:ℝ), ∀ d > (0:ℝ), ∀ x : R3, ∃ E : Finset Site,
      (∀ z ∉ E, Mesh.coeff K d x z = 0) ∧ (∑ z ∈ E, Mesh.coeff K d x z) = 1 ∧
      (∑ z ∈ E, |Mesh.coeff K d x z|) ≤ M := by
  let B := |SchwartzMap.seminorm ℝ 0 0 K| + 1
  have hb : 0 < B := by unfold B; positivity
  have hk (t : ℝ) : |K t| ≤ B := (SchwartzMap.norm_le_seminorm ℝ K t).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨27^3 * B^3, by positivity, fun d hd x => ?_⟩
  let E : Finset Site := Fintype.piFinset (fun i : Fin 3 => Mode.stencil (x i/d))
  have hx : ∀ z ∉ E, Mesh.coeff K d x z = 0 := (coeff_local_stencil hs d x).self_of_nhds
  have hc : E.card = 27^3 := by simp [E, Mode.stencil_card]
  refine ⟨E, hx, coeff_sum_one hs hr hd hx, ?_⟩
  calc
    _ ≤ ∑ _z ∈ E, ∏ _i : Fin 3, B := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Mesh.coeff, Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => hk _
    _ = _ := by
      rw [Finset.sum_const, hc, nsmul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num

include hs hr in
/-- A comparison on the two local stencils passes to the interpolated
covariance with a factor independent of the mesh and evaluation points. -/
lemma liftCov_compare :
    ∃ M > (0:ℝ), ∀ d > (0:ℝ), ∀ c : Site → ℝ, ∀ x y : R3, ∀ u : ℝ, ∀ A ≥ (0:ℝ),
      (∀ z w : Site, ‖x - d • embed z‖ < 20*d → ‖y - d • embed w‖ < 20*d →
        |c (z-w) - u| ≤ A) → |liftCov K d c x y - u| ≤ M * A := by
  obtain ⟨M, hm, h⟩ := coeff_stability hs hr
  refine ⟨M*M, by positivity, fun d hd c x y u A ha hc => ?_⟩
  obtain ⟨E, hx, hx₁, hxM⟩ := h d hd x
  obtain ⟨D, hy, hy₁, hyM⟩ := h d hd y
  have hsum (f g : Site → ℝ) (v : ℝ) :
      (∑ z ∈ E, ∑ w ∈ D, f z * g w * v) = (∑ z ∈ E, f z) * (∑ w ∈ D, g w) * v := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
  have he : liftCov K d c x y - u =
      ∑ z ∈ E, ∑ w ∈ D, Mesh.coeff K d x z * Mesh.coeff K d y w * (c (z-w) - u) := by
    rw [liftCov_sum hx hy]
    simp only [mul_sub, Finset.sum_sub_distrib, hsum, hx₁, hy₁, one_mul]
  rw [he]
  calc
    _ ≤ ∑ z ∈ E, ∑ w ∈ D, |Mesh.coeff K d x z| * |Mesh.coeff K d y w| * A := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      by_cases hz : Mesh.coeff K d x z = 0
      · simp [hz]
      by_cases hw : Mesh.coeff K d y w = 0
      · simp [hw]
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hc z w (coeff_near hs hd hz) (coeff_near hs hd hw))
        (by positivity)
    _ ≤ _ := by
      rw [hsum (fun z => |Mesh.coeff K d x z|) (fun w => |Mesh.coeff K d y w|)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hxM hyM (Finset.sum_nonneg fun _ _ =>
        abs_nonneg _) hm.le) ha

end ConformalQFT.Lattice.Mesh
