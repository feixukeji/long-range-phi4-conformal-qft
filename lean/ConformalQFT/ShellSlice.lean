import ConformalQFT.ShellSliceLine

/-! Poisson summation for the periodized four-dimensional slice. -/

namespace ConformalQFT.Lattice.Shell

open MeasureTheory Set ConformalPhi4
open scoped FourierTransform SchwartzMap Real

namespace Line

private lemma fourier_phase (t : ℝ) (j : ℤ) :
    fourier j (↑(t / (2*π)) : UnitAddCircle) =
      Complex.exp (↑((j:ℝ)*t) * Complex.I) := by
  rw [fourier_coe_apply]
  push_cast
  congr 1
  field_simp

private lemma even_phase (t : ℝ) (j : ℤ) :
    fourier j (↑(t / (2*π)) : UnitAddCircle) + fourier j (↑(-(t / (2*π))) : UnitAddCircle) =
      2 * (Real.cos ((j:ℝ) * t) : ℂ) := by
  rw [← neg_div, fourier_phase, fourier_phase, mul_neg, Complex.ofReal_neg,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

private lemma outside_range {d : ℝ} (hd : 0 ≤ d) (j : ℤ)
    (hj : j ∉ Finset.Icc (-(⌊d⌋₊ : ℤ)) (⌊d⌋₊ : ℤ)) : d < |(j:ℝ)| := by
  have h : ⌊d⌋₊ < j.natAbs := by
    rw [Finset.mem_Icc] at hj
    omega
  have he : (j.natAbs : ℝ) = |(j:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← he]
  exact (Nat.floor_lt hd).mp h

/-- Average the two Poisson identities at opposite points. This avoids any
choice of convention for the sign in the cosine coefficients. -/
lemma periodized (G : 𝓢(ℝ,ℂ)) (he : ∀ u, G (-u) = G u) {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ w : ℝ, d < |w| → 𝓕 G w = 0) (t : ℝ) :
    (∑' k : ℤ, G (t / (2*π) + k)).re =
      ∑ j ∈ Finset.Icc (-(⌊d⌋₊ : ℤ)) (⌊d⌋₊ : ℤ), (𝓕 G j).re * Real.cos ((j:ℝ)*t) := by
  let S := Finset.Icc (-(⌊d⌋₊ : ℤ)) (⌊d⌋₊ : ℤ)
  have hp (u : ℝ) : ∑' k : ℤ, G (u+k) = ∑ j ∈ S, 𝓕 G j * fourier j (u : UnitAddCircle) := by
    rw [G.tsum_eq_tsum_fourier]
    exact tsum_eq_sum fun j hj => by rw [hs _ (outside_range hd j hj), zero_mul]
  have hn (u : ℝ) : (∑' k : ℤ, G (-u+k)) = ∑' k : ℤ, G (u+k) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => G (-u+k))]
    refine tsum_congr fun k => ?_
    change G (-u + ((-k:ℤ):ℝ)) = _
    rw [Int.cast_neg, ← neg_add, he]
  let u := t / (2*π)
  have h : (2:ℂ) * (∑' k : ℤ, G (u+k)) =
      2 * ∑ j ∈ S, 𝓕 G j * (Real.cos ((j:ℝ)*t) : ℂ) := by
    calc
      _ = (∑' k : ℤ, G (u+k)) + ∑' k : ℤ, G (-u+k) := by rw [hn, two_mul]
      _ = _ := by
        rw [hp, hp, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, even_phase]
        ring
  have hr := congrArg Complex.re (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h)
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using hr

end Line

theorem slice_expansion {B : 𝓢(EuclideanSpace ℝ (Fin 4),ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : EuclideanSpace ℝ (Fin 4), 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (η : ℝ) :
    ∃ a : ℤ → ℝ, ∀ x : ℝ, slice F ℓ x η =
      ∑ j ∈ Finset.Icc (- (⌊ℓ/32⌋₊ : ℤ)) (⌊ℓ/32⌋₊ : ℤ), a j * Real.cos ((j:ℝ) * angle x) := by
  obtain ⟨G, hG, hs⟩ := Line.exists_square hB hF hℓ η
  have he (u : ℝ) : G (-u) = G u := by rw [hG, hG, mul_neg, neg_sq]
  refine ⟨fun j => (𝓕 G j).re, fun x => ?_⟩
  rw [← Line.periodized G he (by positivity) hs]
  have heq : (slice F ℓ x η : ℂ) = ∑' k : ℤ, G (angle x / (2*π) + k) := by
    rw [slice, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    have hfreq : 8 * π * (angle x / (2*π) + k) = freq x k := by
      unfold freq
      field_simp
      ring
    rw [hG, hfreq, radius]
  rw [← heq, Complex.ofReal_re]

end ConformalQFT.Lattice.Shell
