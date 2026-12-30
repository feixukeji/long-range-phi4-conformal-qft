import ConformalQFT.Kinetic

/-! Angular momenta on the odd cubic mesh with the first spatial axis twisted.
The representative of the twisted boundary frequency is `+π`. -/

namespace ConformalQFT.Lattice.Mesh

open Set MeasureTheory ConformalPhi4
open scoped InnerProductSpace Real

noncomputable def momentum (N : ℕ) (k : Site) : R3 :=
  WithLp.toLp 2 fun i => (2*Real.pi/(N:ℝ))*((k i:ℝ) + if i = 1 then 1/2 else 0)

noncomputable def character (N : ℕ) (k z : Site) :=
  Complex.exp (↑⟪momentum N k,embed z⟫_ℝ * Complex.I)

lemma grid_width {N : ℕ} (hN : Odd N) : 2 * (N/2) + 1 = N := by
  obtain ⟨a, ha⟩ := hN.exists_bit1
  omega

theorem momentum_mem {N : ℕ} (hN : Odd N) {k : Site} (hk : k ∈ cube (N/2)) :
    momentum N k ∈ zone ∧ Real.pi/(N:ℝ) ≤ ‖momentum N k‖ ∧ 0 < symbol (momentum N k) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN.pos
  have hπ : 0 < 2 * π / (N:ℝ) := by positivity
  have hw : 2 * ((N/2 : ℕ) : ℝ) + 1 = N := by exact_mod_cast grid_width hN
  have hz : momentum N k ∈ zone := by
    intro i
    have hi : |(k i : ℝ)| ≤ ((N/2:ℕ):ℝ) := by
      have hi' : |k i| ≤ ((N/2:ℕ):ℤ) :=
        abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i))
      simpa only [Int.cast_abs, Int.cast_natCast] using Int.cast_le (R := ℝ) |>.mpr hi'
    have hbound : |(k i:ℝ) + (if i = 1 then (1:ℝ)/2 else 0)| ≤ N/2 := by
      refine (abs_add_le _ _).trans ?_
      split <;> norm_num <;> linarith
    change |2 * π / (N:ℝ) * _| ≤ π
    rw [abs_mul, abs_of_pos hπ]
    exact (mul_le_mul_of_nonneg_left hbound hπ.le).trans_eq (by field_simp)
  have hl : π/(N:ℝ) ≤ ‖momentum N k‖ := by
    have hi : (1:ℝ)/2 ≤ |(k 1:ℝ) + 1/2| := by
      rcases le_or_gt 0 (k 1) with h | h
      · have hk' : (0:ℝ) ≤ k 1 := by exact_mod_cast h
        exact le_abs.mpr (Or.inl (by linarith))
      · have hk' : (k 1:ℝ) ≤ -1 := by exact_mod_cast (show k 1 ≤ -1 by omega)
        exact le_abs.mpr (Or.inr (by linarith))
    refine le_trans ?_ (PiLp.norm_apply_le (momentum N k) 1)
    change π / (N:ℝ) ≤ |2 * π / (N:ℝ) * ((k 1:ℝ) + 1/2)|
    rw [abs_mul, abs_of_pos hπ]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hi hπ.le)
  have hn : 0 < ‖momentum N k‖ := lt_of_lt_of_le (by positivity) hl
  exact ⟨hz, hl, lt_of_lt_of_le (by positivity) (symbol_lower hz)⟩

namespace Grid

noncomputable section

def wave (N : ℕ) (t : ℝ) := Complex.exp (↑(2*π/(N:ℝ)*t) * Complex.I)
def plain (N : ℕ) (k z : Site) := ∏ i, wave N ((k i:ℝ) * (z i:ℝ))

@[simp] lemma wave_zero (N : ℕ) : wave N 0 = 1 := by simp [wave]

lemma wave_add (N : ℕ) (t u : ℝ) : wave N (t+u) = wave N t * wave N u := by
  rw [wave, wave, wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_sub (N : ℕ) (t u : ℝ) : wave N t * star (wave N u) = wave N (t-u) := by
  rw [wave, wave, wave, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

lemma wave_period {N : ℕ} (hN : Odd N) (j : ℤ) : wave N ((N:ℝ) * j) = 1 := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  rw [wave, ← Complex.exp_int_mul_two_pi_mul_I j]
  congr 1
  push_cast
  field_simp

lemma wave_twist {N : ℕ} (hN : Odd N) (j : ℤ) :
    wave N ((N:ℝ) * j / 2) = (-1:ℂ)^j := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  rw [wave, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp

lemma split (N : ℕ) (k z : Site) : character N k z = wave N ((z 1:ℝ) / 2) * plain N k z := by
  have he : ⟪momentum N k,embed z⟫_ℝ = 2*π/(N:ℝ)*((z 1:ℝ)/2) +
      ∑ i, 2*π/(N:ℝ)*((k i:ℝ)*(z i:ℝ)) := by
    simp [PiLp.inner_apply, momentum, embed, Fin.sum_univ_three]
    ring
  rw [character, he, plain, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rfl

lemma plain_shift {N : ℕ} (hN : Odd N) (k z a : Site) :
    plain N k (z + N • a) = plain N k z := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : (k i : ℝ) * ((z + N • a) i : ℝ) =
      (k i : ℝ) * (z i : ℝ) + N * ((k i * a i : ℤ) : ℝ) := by
    change (k i : ℝ) * ((z i + N • a i : ℤ) : ℝ) = _
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [he, wave_add, wave_period hN, mul_one]

lemma pair (N : ℕ) (k l z : Site) :
    character N k z * star (character N l z) = plain N z (k-l) := by
  rw [split, split, star_mul', mul_mul_mul_comm, wave_sub, sub_self, wave_zero, one_mul,
    plain, plain, plain, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wave_sub, Pi.sub_apply, Int.cast_sub]
  congr 1
  ring

end
end Grid

theorem character_shift {N : ℕ} (hN : Odd N) (k z a : Site) :
    character N k (z + N • a) = (-1:ℂ)^(a 1) * character N k z := by
  have he : (((z + N • a) 1 : ℤ) : ℝ) / 2 = (N:ℝ) * a 1 / 2 + (z 1:ℝ) / 2 := by
    change ((z 1 + N • a 1 : ℤ) : ℝ) / 2 = _
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [Grid.split, Grid.split, he, Grid.wave_add, Grid.wave_twist hN,
    Grid.plain_shift hN, mul_assoc]

end ConformalQFT.Lattice.Mesh
