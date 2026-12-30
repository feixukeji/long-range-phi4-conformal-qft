import ConformalQFT.MeshWave
import ConformalQFT.ShellFinite

/-! Interpolation of a lattice covariance in both variables. Local finiteness
reduces the quadratic form and the spectral integral to finite sums. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap FourierTransform InnerProductSpace ComplexConjugate

noncomputable def liftCov (K : 𝓢(ℝ,ℝ)) (d : ℝ) (c : Site → ℝ) (x y : R3) :=
  ∑' z : Site, ∑' w : Site, coeff K d x z * coeff K d y w * c (z-w)

lemma liftCov_sum {K : 𝓢(ℝ,ℝ)} {d : ℝ} {x y : R3} {E D : Finset Site}
    (hx : ∀ z ∉ E, coeff K d x z = 0) (hy : ∀ w ∉ D, coeff K d y w = 0) (c : Site → ℝ) :
    liftCov K d c x y = ∑ z ∈ E, ∑ w ∈ D, coeff K d x z * coeff K d y w * c (z-w) := by
  rw [liftCov, tsum_eq_sum (s := E)]
  · exact Finset.sum_congr rfl fun _ _ => tsum_eq_sum fun w hw => by rw [hy w hw, mul_zero, zero_mul]
  · intro z hz
    simp only [hx z hz, zero_mul, tsum_zero]

lemma liftCov_cardinal {K : 𝓢(ℝ,ℝ)} (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    {d : ℝ} (hd : 0 < d) (c : Site → ℝ) (z w : Site) :
    liftCov K d c (d • embed z) (d • embed w) = c (z-w) := by
  have he (u : Site) : ∀ v ∉ ({u} : Finset Site), coeff K d (d • embed u) v = 0 := by
    intro v hv
    rw [coeff_cardinal hc hd, if_neg (by simpa using hv)]
  rw [liftCov_sum (he z) (he w)]
  simp [coeff_cardinal hc hd]

private lemma positive_fintype {c : Site → ℝ}
    (hp : ∀ (n : ℕ) (z : Fin n → Site) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * c (z i - z j))
    {ι : Type} [Fintype ι] (z : ι → Site) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * c (z i - z j) := by
  let e := (Fintype.equivFin ι).symm
  refine (hp _ (z ∘ e) (a ∘ e)).trans_eq ?_
  exact Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

/-- Index the lattice quadratic form by the pairs `(i,z)` with `z` in
the stencil at `x i`. Stencils need not be disjoint. -/
lemma liftCov_positive {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d : ℝ)
    {c : Site → ℝ} (hp : ∀ (n : ℕ) (z : Fin n → Site) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * c (z i - z j))
    (n : ℕ) (x : Fin n → R3) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * liftCov K d c (x i) (x j) := by
  choose E hE using fun i => coeff_local hs d (x i)
  have he (i j : Fin n) := liftCov_sum (hE i).self_of_nhds (hE j).self_of_nhds c
  let z (u : Σ i, ↥(E i)) : Site := u.2.val
  let b (u : Σ i, ↥(E i)) := a u.1 * coeff K d (x u.1) (z u)
  refine (positive_fintype hp z b).trans_eq ?_
  simp only [Fintype.sum_sigma, b, z, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort (E i)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort (E j)]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

private lemma embed_difference (z w : Site) : embed (z-w) = embed z - embed w := by
  ext i
  exact Int.cast_sub (z i) (w i)

lemma liftCov_range {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {c : Site → ℝ} {R : ℝ} (hr : ∀ z, R < ‖d • embed z‖ → c z = 0)
    (x y : R3) (hxy : R + 40*d < ‖x-y‖) : liftCov K d c x y = 0 := by
  have he (z w : Site) : coeff K d x z * coeff K d y w * c (z-w) = 0 := by
    by_cases hz : coeff K d x z = 0
    · rw [hz, zero_mul, zero_mul]
    by_cases hw : coeff K d y w = 0
    · rw [hw, mul_zero, zero_mul]
    have h : R < ‖d • embed (z-w)‖ := by
      rw [embed_difference, smul_sub]
      have hy := coeff_near hs hd hw
      rw [norm_sub_rev] at hy
      linarith [coeff_near hs hd hz, norm_sub_le_norm_sub_add_norm_sub x (d • embed z) y,
        norm_sub_le_norm_sub_add_norm_sub (d • embed z) (d • embed w) y]
    rw [hr _ h, mul_zero]
  simp only [liftCov, he, tsum_zero]

private lemma scaled_wave_sum {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {x : R3} {E : Finset Site} (hx : ∀ z ∉ E, coeff K d x z = 0)
    (p : R3) :
    wave K d (d⁻¹ • p) x = ∑ z ∈ E, (coeff K d x z : ℂ) * oscillation p (embed z) := by
  rw [wave_sum hs, tsum_eq_sum (s := E)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hd.ne', oscillation]
  · intro z hz
    rw [hx z hz, Complex.ofReal_zero, zero_mul]

lemma oscillation_sub (p x y : R3) :
    oscillation p x * conj (oscillation p y) = oscillation p (x-y) := by
  rw [oscillation, oscillation, oscillation, ← Complex.exp_conj, ← Complex.exp_add,
    inner_sub_right, Complex.ofReal_sub, sub_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, sub_eq_add_neg]

private lemma harmonic_pair (p : R3) (z w : Site) (a b : ℝ) :
    ((a:ℂ) * oscillation p (embed z) * conj ((b:ℂ) * oscillation p (embed w))).re =
      a * b * harmonic (z-w) p := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, oscillation_sub, ← embed_difference, oscillation,
    Complex.exp_ofReal_mul_I_re]
  simp [PiLp.inner_apply, embed, harmonic, mul_comm]

private lemma wave_pair_sum {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {x y : R3} {E D : Finset Site}
    (hx : ∀ z ∉ E, coeff K d x z = 0) (hy : ∀ w ∉ D, coeff K d y w = 0) (p : R3) :
    (wave K d (d⁻¹ • p) x * conj (wave K d (d⁻¹ • p) y)).re =
      ∑ z ∈ E, ∑ w ∈ D, coeff K d x z * coeff K d y w * harmonic (z-w) p := by
  rw [scaled_wave_sum hs hd hx, scaled_wave_sum hs hd hy, map_sum, Finset.sum_mul_sum]
  simp only [Complex.re_sum, harmonic_pair]

theorem liftCov_fourier {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {v : R3 → ℝ} (hv : IntegrableOn v zone) (x y : R3) :
    liftCov K d (Shell.fourier v) x y =
      (∫ p in zone, v p * (wave K d (d⁻¹ • p) x * conj (wave K d (d⁻¹ • p) y)).re) /
        (2*Real.pi)^3 := by
  obtain ⟨E, hx⟩ := coeff_local hs d x
  obtain ⟨D, hy⟩ := coeff_local hs d y
  let g (z w : Site) (p : R3) := coeff K d x z * coeff K d y w * (v p * harmonic (z-w) p)
  have hi (z w : Site) : IntegrableOn (g z w) zone :=
    (Integrable.mul_bdd hv (harmonic_continuous (z-w)).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)).const_mul _
  have hj (z : Site) : IntegrableOn (fun p => ∑ w ∈ D, g z w p) zone :=
    integrable_finsetSum _ fun w _ => hi z w
  have he (p : R3) : v p * (wave K d (d⁻¹ • p) x * conj (wave K d (d⁻¹ • p) y)).re =
      ∑ z ∈ E, ∑ w ∈ D, g z w p := by
    rw [wave_pair_sum hs hd hx.self_of_nhds hy.self_of_nhds]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [liftCov_sum hx.self_of_nhds hy.self_of_nhds]
  simp only [Shell.fourier, ← mul_div_assoc, ← Finset.sum_div, he]
  rw [integral_finsetSum _ fun z _ => hj z]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun w _ => hi z w]
  simp only [g, integral_const_mul]

end ConformalQFT.Lattice.Mesh
