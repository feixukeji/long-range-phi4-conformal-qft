import ConformalQFT.MeshFrequencies
import ConformalQFT.MeshMatrixReal
import ConformalQFT.MeshBlocks

/-! Signed periodization and discrete Fourier inversion on an odd box.
The half-step frequency shift is in coordinate `1`. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4
open scoped Real FourierTransform SchwartzMap

noncomputable def period (N : ℕ) (c : Site → ℝ) (z : Site) :=
  ∑' w : Site, (-1:ℝ)^(w 1) * c (z - N • w)

noncomputable def discrete (N : ℕ) (f : R3 → ℝ) (z : Site) :=
  (∑ k ∈ cube (N/2), f (momentum N k) * harmonic z (momentum N k)) / (N:ℝ)^3

private lemma period_translate {N : ℕ} (hN : Odd N) {c : Site → ℝ}
    (hz : ∀ z ∉ cube (N/2), c z = 0) {x : Site} (hx : x ∈ cube (N/2)) (w : Site) :
    period N c (x + N • w) = (-1:ℝ)^(w 1) * c x := by
  have hw : blockIndex N (x + N • w) = w :=
    (mem_sites_iff_index hN _ _).mp (Finset.mem_image.mpr ⟨x, hx, add_comm _ _⟩)
  rw [period, tsum_eq_single w, add_sub_cancel_right]
  intro v hv
  have hout : x + N • w - N • v ∉ cube (N/2) := by
    intro h
    have he : blockIndex N (x + N • w) = v :=
      (mem_sites_iff_index hN _ _).mp (Finset.mem_image.mpr ⟨_, h, add_sub_cancel _ _⟩)
    exact hv (he.symm.trans hw)
  rw [hz _ hout, mul_zero]

theorem period_local {N : ℕ} (hN : Odd N) {c : Site → ℝ} (hz : ∀ z ∉ cube (N/2), c z = 0)
    {z : Site} (h : z ∈ cube (N/2)) : period N c z = c z := by
  simpa using period_translate hN hz h 0

private lemma discrete_translate {N : ℕ} (hN : Odd N) (f : R3 → ℝ) (x w : Site) :
    discrete N f (x + N • w) = (-1:ℝ)^(w 1) * discrete N f x := by
  have hs : (-1:ℂ)^(w 1) = ↑((-1:ℝ)^(w 1)) := by rw [Complex.ofReal_zpow]; simp
  rw [discrete, discrete, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Grid.character_re, ← Grid.character_re, character_shift hN, hs,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm]

/-- Evenness cancels the sine part in the cosine subtraction formula. -/
private lemma even_product {N : ℕ} {c : Site → ℝ} (hc : ∀ z, c (-z) = c z)
    (x : Site) (p : R3) :
    (∑ y ∈ cube (N/2), c y * harmonic y p) * harmonic x p =
      ∑ y ∈ cube (N/2), c y * harmonic (x-y) p := by
  have hm (y : Site) (hy : y ∈ cube (N/2)) : -y ∈ cube (N/2) := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hy ⊢
    intro i
    specialize hy i
    omega
  have he : (∑ y ∈ cube (N/2), c y * harmonic (x+y) p) =
      ∑ y ∈ cube (N/2), c y * harmonic (x-y) p := by
    refine Finset.sum_nbij' Neg.neg Neg.neg hm hm (fun y _ => neg_neg y)
      (fun y _ => neg_neg y) fun y _ => ?_
    rw [hc, sub_neg_eq_add]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = (∑ y ∈ cube (N/2), c y * harmonic (x+y) p) +
        ∑ y ∈ cube (N/2), c y * harmonic (x-y) p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [harmonic, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Real.cos_add, Real.cos_sub]
      ring
    _ = _ := by rw [he, two_mul]

private lemma harmonic_orthogonal {N : ℕ} (hN : Odd N) {x y : Site}
    (hx : x ∈ cube (N/2)) (hy : y ∈ cube (N/2)) :
    (∑ k ∈ cube (N/2), harmonic (x-y) (momentum N k)) =
      if y = x then (N:ℝ)^3 else 0 := by
  simp_rw [← Grid.character_re]
  rw [← Complex.re_sum, character_sum hN]
  by_cases he : y = x
  · subst y
    have hn : (N:ℂ)^3 = ↑((N:ℝ)^3) := by simp
    simp only [sub_self, Pi.zero_apply, dvd_zero, forall_const, if_true, Int.zero_ediv,
      zpow_zero, mul_one, hn, Complex.ofReal_re]
  have hd : ¬ ∀ i, (N:ℤ) ∣ (x-y) i := by
    intro h
    apply he
    funext i
    have hw := grid_width hN
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i) (by omega))).symm
  rw [if_neg hd, if_neg he, Complex.zero_re]

private lemma discrete_local {N : ℕ} (hN : Odd N) {c : Site → ℝ} (hc : ∀ z, c (-z) = c z)
    {f : R3 → ℝ} (hf : ∀ p, f p = ∑ z ∈ cube (N/2), c z * harmonic z p)
    {x : Site} (hx : x ∈ cube (N/2)) : discrete N f x = c x := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  rw [discrete, div_eq_iff (pow_ne_zero 3 hn)]
  simp_rw [hf, even_product (N := N) hc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [harmonic_orthogonal hN hx hx, if_pos rfl]
  · intro y hy hne
    rw [harmonic_orthogonal hN hx hy, if_neg hne, mul_zero]

theorem discrete_period {N : ℕ} (hN : Odd N) {c : Site → ℝ} (hc : ∀ z, c (-z) = c z)
    (hz : ∀ z ∉ cube (N/2), c z = 0) {f : R3 → ℝ}
    (hf : ∀ p, f p = ∑ z ∈ cube (N/2), c z * harmonic z p) (z : Site) :
    discrete N f z = period N c z := by
  obtain ⟨w, hw, _⟩ := partition hN z
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  rw [add_comm (N • w), discrete_translate hN, discrete_local hN hc hf hx,
    period_translate hN hz hx w]

end ConformalQFT.Lattice.Mesh
