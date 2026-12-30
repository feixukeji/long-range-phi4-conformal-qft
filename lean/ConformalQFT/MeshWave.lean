import ConformalQFT.MeshTensor
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform Fréchet derivative bounds for the three-dimensional interpolated
plane wave and the difference from the original wave. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap ContDiff InnerProductSpace

noncomputable def oscillation (p x : R3) := Complex.exp (↑⟪p,x⟫_ℝ * Complex.I)

lemma oscillation_prod (p x : R3) : oscillation p x = ∏ i, plane (p i) (x i) := by
  have he : ⟪p,x⟫_ℝ = ∑ i, p i * x i := by simp [PiLp.inner_apply, mul_comm]
  simp only [oscillation, plane, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, he]

/-- The frequency power is kept explicit, including the case `p = 0`. -/
private def DerivBound (p : R3) (A : ℝ) (f : R3 → ℂ) : Prop :=
  0 ≤ A ∧ ContDiff ℝ ∞ f ∧ ∀ n : ℕ, n ≤ 10 → ∀ x : R3,
    ‖iteratedFDeriv ℝ n f x‖ ≤ A * ‖p‖^n

private lemma DerivBound.add {p : R3} {A B : ℝ} {f g : R3 → ℂ}
    (hf : DerivBound p A f) (hg : DerivBound p B g) : DerivBound p (A+B) (f+g) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun n hn x => ?_⟩
  rw [iteratedFDeriv_add (contDiff_infty.mp hf.2.1 n) (contDiff_infty.mp hg.2.1 n),
    Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 n hn x) (hg.2.2 n hn x))

/-- For each term in the Leibniz sum the orders add to `n`. The sum of
the binomial coefficients costs at most `2^10`. -/
private lemma DerivBound.mul {p : R3} {A B : ℝ} {f g : R3 → ℂ}
    (hf : DerivBound p A f) (hg : DerivBound p B g) : DerivBound p (2^10 * A * B) (f*g) := by
  obtain ⟨ha, hsf, hbf⟩ := hf
  obtain ⟨hb, hsg, hbg⟩ := hg
  refine ⟨by positivity, hsf.mul hsg, fun n hn x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (contDiff_infty.mp hsf n) (contDiff_infty.mp hsg n)
    x (n := n) le_rfl).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A * B * ‖p‖^n) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range_succ_iff.mp hi
      calc
        _ ≤ (n.choose i : ℝ) * (A * ‖p‖^i) * (B * ‖p‖^(n-i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hbf i (hi'.trans hn) x) (by positivity))
            (hbg (n-i) (by omega) x) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show ‖p‖^n = ‖p‖^i * ‖p‖^(n-i) by rw [← pow_add, Nat.add_sub_of_le hi']]
          ring
    _ = (2:ℝ)^n * (A * B * ‖p‖^n) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ 2^10 * (A * B * ‖p‖^n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (by positivity)
    _ = _ := by ring

/-- Pulling back along a coordinate projection does not increase derivative norms. -/
private lemma coord_bound (p : R3) (i : Fin 3) {A : ℝ} (ha : 0 ≤ A)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, n ≤ 10 → ∀ t : ℝ, ‖iteratedDeriv n f t‖ ≤ A * |p i|^n) :
    DerivBound p A (fun x => f (x i)) := by
  let T : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have ht : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x i
  refine ⟨ha, hf.comp T.contDiff, fun n hn x => ?_⟩
  change ‖iteratedFDeriv ℝ n (f ∘ T) x‖ ≤ _
  rw [T.iteratedFDeriv_comp_right (contDiff_infty.mp hf n) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans ?_
  exact (h n hn (T x)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le p i) n) ha)

private lemma plane_norm (q t : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (plane q) t‖ = |q|^n := by
  rw [Mode.plane_deriv, norm_mul, show ‖plane q t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, one_mul]

/-- Replace one coordinate at a time, so every term contains exactly
one interpolation error, regardless of the size of `d * ‖p‖`. -/
private lemma product_error {p : R3} {A E : ℝ} {u v : Fin 3 → R3 → ℂ}
    (hu : ∀ i, DerivBound p A (u i)) (hv : ∀ i, DerivBound p A (v i))
    (he : ∀ i, DerivBound p (A*E) (u i - v i)) :
    DerivBound p (3 * (2^10 * (2^10 * A * A) * A) * E)
      (u 0 * u 1 * u 2 - v 0 * v 1 * v 2) := by
  have h₀ := ((he 0).mul (hu 1)).mul (hu 2)
  have h₁ := ((hv 0).mul (he 1)).mul (hu 2)
  have h₂ := ((hv 0).mul (hv 1)).mul (he 2)
  convert (h₀.add h₁).add h₂ using 1 <;> ring

theorem wave_bounds {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n)) :
    ∃ C > (0:ℝ), ∀ d > (0:ℝ), ∀ p : R3, ContDiff ℝ ∞ (wave K d p) ∧
      ∀ n : ℕ, n ≤ 10 → ∀ x : R3,
        ‖iteratedFDeriv ℝ n (wave K d p) x‖ ≤ C * ‖p‖^n ∧
        ‖iteratedFDeriv ℝ n (wave K d p - oscillation p) x‖ ≤ C * d * ‖p‖^(n+1) := by
  obtain ⟨C, hc, h⟩ := mode_bounds hs hr
  let A := C+1
  let B := (2:ℝ)^10 * (2^10 * A * A) * A
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hca : C ≤ A := le_add_of_nonneg_right zero_le_one
  refine ⟨3*B, by positivity, fun d hd p => ?_⟩
  let u (i : Fin 3) (x : R3) := mode K d (p i) (x i)
  let v (i : Fin 3) (x : R3) := plane (p i) (x i)
  have hu (i : Fin 3) : DerivBound p A (u i) := by
    obtain ⟨hf, ht⟩ := h d hd (p i)
    exact coord_bound p i ha.le hf fun n hn t =>
      (ht n hn t).1.trans (mul_le_mul_of_nonneg_right hca (by positivity))
  have hv (i : Fin 3) : DerivBound p A (v i) := by
    refine coord_bound p i ha.le (Mode.smooth_plane (p i)) fun n _ t => ?_
    rw [plane_norm]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hc.le)
  have he (i : Fin 3) : DerivBound p (A * (d * ‖p‖)) (u i - v i) := by
    obtain ⟨hf, ht⟩ := h d hd (p i)
    refine coord_bound p i (by positivity) (hf.sub (Mode.smooth_plane (p i))) fun n hn t => ?_
    refine (ht n hn t).2.trans ?_
    have hi : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
    rw [pow_succ', ← mul_assoc, ← mul_assoc A]
    gcongr
  have hw : wave K d p = u 0 * u 1 * u 2 := by
    funext x
    exact Fin.prod_univ_three (fun i => mode K d (p i) (x i))
  have ho : oscillation p = v 0 * v 1 * v 2 := by
    funext x
    rw [oscillation_prod, Fin.prod_univ_three]
    rfl
  rw [hw, ho]
  have hm := ((hu 0).mul (hu 1)).mul (hu 2)
  have hdif := product_error hu hv he
  refine ⟨hm.2.1, fun n hn x => ⟨(hm.2.2 n hn x).trans ?_, (hdif.2.2 n hn x).trans_eq ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (show B ≤ 3*B by linarith) (by positivity)
  · change 3*B * (d*‖p‖) * ‖p‖^n = _
    rw [pow_succ]
    ring

end ConformalQFT.Lattice.Mesh
