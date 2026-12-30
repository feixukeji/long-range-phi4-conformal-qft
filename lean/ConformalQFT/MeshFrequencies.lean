import ConformalQFT.MeshFrequenciesBasic

/-! Orthogonality in both variables for the shifted discrete Fourier transform. -/

namespace ConformalQFT.Lattice.Mesh

open Set MeasureTheory ConformalPhi4
open scoped InnerProductSpace Real

namespace Grid

private lemma wave_one_iff {N : ℕ} (hN : Odd N) (z : ℤ) :
    wave N z = 1 ↔ (N:ℤ) ∣ z := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz
    have he : (z:ℂ) / N * (2 * (π:ℂ) * Complex.I) = m * (2 * (π:ℂ) * Complex.I) := by
      rw [← hm]
      push_cast
      ring
    have hπ : 2 * (π:ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq := (div_eq_iff hn).mp (mul_right_cancel₀ hπ he)
    refine ⟨m, ?_⟩
    rw [mul_comm]
    exact_mod_cast heq
  · rintro ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_natCast, wave_period hN]

private lemma wave_pow (N n : ℕ) (z : ℤ) : wave N z ^ n = wave N ((n:ℝ) * z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← wave_add, Nat.cast_succ, add_mul, one_mul]

private lemma geometric {N : ℕ} (hN : Odd N) (z : ℤ) (hz : ¬ (N:ℤ) ∣ z) :
    (∑ j ∈ Finset.Icc (-((N/2:ℕ):ℤ)) ((N/2:ℕ):ℤ), wave N ((j:ℝ) * z)) = 0 := by
  have hn := grid_width hN
  have hsum : (∑ n ∈ Finset.range N, wave N z ^ n) = 0 := by
    rw [geom_sum_eq ((wave_one_iff hN z).not.mpr hz), wave_pow, wave_period hN, sub_self, zero_div]
  let M : ℤ := (N/2:ℕ)
  calc
    _ = ∑ n ∈ Finset.range N, wave N (((n:ℝ) - M) * z) := by
      refine Finset.sum_bij' (fun j _ => (j+M).toNat) (fun n _ => (n:ℤ) - M) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        unfold M
        omega
      · intro n hn'
        rw [Finset.mem_range] at hn'
        rw [Finset.mem_Icc]
        unfold M
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        unfold M
        omega
      · intro n _
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h : ((j+M).toNat:ℤ) - M = j := by unfold M; omega
        have he : ((j+M).toNat:ℝ) - M = j := by exact_mod_cast h
        rw [he]
    _ = (∑ n ∈ Finset.range N, wave N z ^ n) * wave N (-(M:ℝ) * z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [wave_pow, ← wave_add, ← add_mul, sub_eq_add_neg]
    _ = 0 := by rw [hsum, zero_mul]

lemma plain_sum {N : ℕ} (hN : Odd N) (z : Site) :
    (∑ k ∈ cube (N/2), plain N k z) = if (∀ i, (N:ℤ) ∣ z i) then (N:ℂ)^3 else 0 := by
  split_ifs with hz
  · choose a ha using hz
    have he : z = N • a := by
      funext i
      change z i = N • a i
      rw [nsmul_eq_mul, ha]
    have hu (k : Site) : plain N k z = 1 := by
      rw [he, ← zero_add (N • a), plain_shift hN]
      simp [plain]
    have hc : (cube (N/2)).card = N^3 := by
      rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
      congr 1
      have := grid_width hN
      omega
    simp only [hu, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_pow, mul_one]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    unfold cube plain
    rw [Finset.sum_prod_piFinset _ (fun j (k : ℤ) => wave N ((k:ℝ) * z j))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (geometric hN _ hi)

end Grid

theorem character_sum {N : ℕ} (hN : Odd N) (z : Site) :
    (∑ k ∈ cube (N/2), character N k z) =
      if (∀ i, (N:ℤ) ∣ z i) then (N:ℂ)^3 * (-1:ℂ)^(z 1 / (N:ℤ)) else 0 := by
  simp only [Grid.split, ← Finset.mul_sum, Grid.plain_sum hN]
  split_ifs with hz
  · have he : (z 1:ℝ) = (N:ℝ) * ((z 1 / (N:ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' (hz 1)).symm
    rw [he, Grid.wave_twist hN, mul_comm]
  · rw [mul_zero]

theorem site_sum {N : ℕ} (hN : Odd N) {k l : Site} (hk : k ∈ cube (N/2)) (hl : l ∈ cube (N/2)) :
    (∑ z ∈ cube (N/2), character N k z * star (character N l z)) =
      if k = l then (N:ℂ)^3 else 0 := by
  have he : (∀ i, (N:ℤ) ∣ (k-l) i) ↔ k = l := by
    constructor
    · intro h
      have hw := grid_width hN
      funext i
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl i)
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i) (by omega))
    · rintro rfl
      simp
  simp only [Grid.pair, Grid.plain_sum hN, he]

end ConformalQFT.Lattice.Mesh
