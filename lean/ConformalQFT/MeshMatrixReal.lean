import ConformalQFT.MeshFrequencies

/-! Reality of the shifted Fourier sum for a real function of the lattice
symbol. At the upper endpoint of the twisted axis, `+π` represents `-π`. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Matrix
open scoped InnerProductSpace Real ComplexConjugate

abbrev Box (N : ℕ) := ↥(cube (N/2))

noncomputable def operator (N : ℕ) (s : ℝ) : Matrix (Box N) (Box N) ℝ :=
  Matrix.of fun i j => (∑ k ∈ cube (N/2), (symbol (momentum N k))^s *
    harmonic (i.val-j.val) (momentum N k)) / (N:ℝ)^3

namespace Grid

def opposite (N : ℕ) (k : Site) : Site := fun i =>
  if i = 1 then (if k i = ((N/2:ℕ):ℤ) then k i else -k i - 1) else -k i

lemma opposite_mem (N : ℕ) (k : Site) (hk : k ∈ cube (N/2)) :
    opposite N k ∈ cube (N/2) := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  intro i
  specialize hk i
  unfold opposite
  split_ifs <;> omega

lemma opposite_twice (N : ℕ) (k : Site) (hk : k ∈ cube (N/2)) :
    opposite N (opposite N k) = k := by
  funext i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  simp only [opposite]
  split_ifs <;> omega

lemma momentum_opposite {N : ℕ} (hN : Odd N) (k : Site) (i : Fin 3) :
    momentum N (opposite N k) i = -momentum N k i +
      (if i = 1 ∧ k 1 = ((N/2:ℕ):ℤ) then 2*π else 0) := by
  have hp : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  have hw : 2 * ((N/2:ℕ):ℝ) + 1 = N := by exact_mod_cast grid_width hN
  by_cases hi : i = 1
  · subst i
    by_cases hk : k 1 = ((N/2:ℕ):ℤ)
    · simp only [momentum, opposite, WithLp.ofLp_toLp, if_true, hk, and_self,
        Int.cast_natCast]
      field_simp
      linarith
    · simp only [momentum, opposite, WithLp.ofLp_toLp, if_true, if_neg hk, true_and,
        Int.cast_sub, Int.cast_neg, Int.cast_one]
      ring
  · simp [momentum, opposite, hi]

lemma symbol_opposite {N : ℕ} (hN : Odd N) (k : Site) :
    symbol (momentum N (opposite N k)) = symbol (momentum N k) := by
  unfold symbol
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentum_opposite hN]
  split <;> simp [Real.cos_add_two_pi]

lemma phase_eq (N : ℕ) (k z : Site) :
    ⟪momentum N k, embed z⟫_ℝ = ∑ i, momentum N k i * (z i : ℝ) := by
  simp [PiLp.inner_apply, embed, mul_comm]

lemma character_re (N : ℕ) (k z : Site) :
    (character N k z).re = harmonic z (momentum N k) := by
  rw [character, Complex.exp_ofReal_mul_I_re, phase_eq, harmonic]

lemma character_sub (N : ℕ) (k x y : Site) :
    character N k (x-y) = character N k x * star (character N k y) := by
  have he : embed (x-y) = embed x - embed y := by
    ext i
    exact Int.cast_sub (x i) (y i)
  rw [character, character, character, he, inner_sub_right, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  congr 1
  ring

lemma character_opposite {N : ℕ} (hN : Odd N) (k z : Site) :
    character N (opposite N k) z = conj (character N k z) := by
  let j : ℤ := if k 1 = ((N/2:ℕ):ℤ) then z 1 else 0
  have he : ⟪momentum N (opposite N k), embed z⟫_ℝ =
      -⟪momentum N k, embed z⟫_ℝ + (j:ℝ) * (2*π) := by
    rw [phase_eq, phase_eq]
    simp only [Fin.sum_univ_three, momentum_opposite hN]
    by_cases hk : k 1 = ((N/2:ℕ):ℤ) <;> simp only [j, hk, if_true, if_false,
      true_and, and_false, Int.cast_zero, show (0:Fin 3) ≠ 1 by decide,
      show (2:Fin 3) ≠ 1 by decide, false_and] <;> ring
  rw [character, character, he, ← Complex.exp_conj]
  rw [show (↑(-⟪momentum N k, embed z⟫_ℝ + (j:ℝ) * (2*π)) : ℂ) * Complex.I =
      conj (↑⟪momentum N k, embed z⟫_ℝ * Complex.I) + j * (2 * (π:ℂ) * Complex.I) by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The equality is valid for arbitrary real spectral weights, without
regularity or sign assumptions. -/
lemma real_sum {N : ℕ} (hN : Odd N) (w : ℝ → ℝ) (z : Site) :
    (↑(∑ k ∈ cube (N/2), w (symbol (momentum N k)) * harmonic z (momentum N k)) : ℂ) =
    ∑ k ∈ cube (N/2), (w (symbol (momentum N k)) : ℂ) * character N k z := by
  let S := ∑ k ∈ cube (N/2), (w (symbol (momentum N k)) : ℂ) * character N k z
  have hc : conj S = S := by
    unfold S
    rw [map_sum]
    refine Finset.sum_nbij' (opposite N) (opposite N) (opposite_mem N) (opposite_mem N)
      (opposite_twice N) (opposite_twice N) fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, character_opposite hN, symbol_opposite hN]
  refine Eq.trans ?_ (Complex.conj_eq_iff_re.mp hc)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, character_re]

end Grid
end ConformalQFT.Lattice.Mesh
