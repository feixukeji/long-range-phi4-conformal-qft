import ConformalQFT.MeshCov
import ConformalQFT.MeshMixedFinite

/-! Mixed derivatives in frequency space. We differentiate the finite
stencils and only then use the integral for each lattice Fourier coefficient. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap ContDiff FourierTransform ComplexConjugate

open private scaled_wave_sum harmonic_pair from ConformalQFT.MeshCov

lemma iteratedFDeriv_wave_sum {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {x : R3} {E : Finset Site}
    (hx : ∀ᶠ u in nhds x, ∀ z ∉ E, coeff K d u z = 0)
    {m : ℕ} (a : Fin m → R3) (p : R3) :
    iteratedFDeriv ℝ m (wave K d (d⁻¹ • p)) x a =
      ∑ z ∈ E, (diff m a (fun u => coeff K d u z) x : ℂ) * oscillation p (embed z) := by
  have he : wave K d (d⁻¹ • p) =ᶠ[nhds x]
      fun u => ∑ z ∈ E, coeff K d u z • oscillation p (embed z) := by
    filter_upwards [hx] with u hu
    simpa only [Complex.real_smul] using scaled_wave_sum hs hd hu p
  rw [(he.iteratedFDeriv ℝ m).self_of_nhds,
    iteratedFDeriv_coeff_sum K d E (fun z => oscillation p (embed z)) a x]
  simp only [Complex.real_smul]

private lemma fourier_pairing {v : R3 → ℝ} (hv : IntegrableOn v zone)
    (E D : Finset Site) (A B : Site → ℝ) :
    (∑ z ∈ E, ∑ w ∈ D, A z * B w * Shell.fourier v (z-w)) =
      (∫ p in zone, v p * ((∑ z ∈ E, (A z : ℂ) * oscillation p (embed z)) *
        conj (∑ w ∈ D, (B w : ℂ) * oscillation p (embed w))).re) / (2*Real.pi)^3 := by
  let g (z w : Site) (p : R3) := A z * B w * (v p * harmonic (z-w) p)
  have hi (z w : Site) : IntegrableOn (g z w) zone :=
    Integrable.const_mul (hv.mul_continuousOn (harmonic_continuous _).continuousOn zone_compact) _
  have hj (z : Site) : IntegrableOn (fun p => ∑ w ∈ D, g z w p) zone :=
    integrable_finsetSum _ fun w _ => hi z w
  have he (p : R3) : v p * ((∑ z ∈ E, (A z : ℂ) * oscillation p (embed z)) *
      conj (∑ w ∈ D, (B w : ℂ) * oscillation p (embed w))).re =
      ∑ z ∈ E, ∑ w ∈ D, g z w p := by
    rw [map_sum, Finset.sum_mul_sum]
    simp only [Complex.re_sum, harmonic_pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [Shell.fourier, ← mul_div_assoc, ← Finset.sum_div, he]
  rw [integral_finsetSum _ fun z _ => hj z]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun w _ => hi z w]
  simp only [g, integral_const_mul]

/-- The two arguments contribute separate derivatives of the interpolated
wave and its conjugate. This identity holds at arbitrary orders. -/
lemma mixed_fourier {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {v : R3 → ℝ} (hv : IntegrableOn v zone)
    {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3) (x y : R3) :
    mixed m n a b (liftCov K d (Shell.fourier v)) x y =
      (∫ p in zone, v p * (iteratedFDeriv ℝ m (wave K d (d⁻¹ • p)) x a *
        conj (iteratedFDeriv ℝ n (wave K d (d⁻¹ • p)) y b)).re) / (2*Real.pi)^3 := by
  obtain ⟨E, hx⟩ := coeff_local hs d x
  obtain ⟨D, hy⟩ := coeff_local hs d y
  rw [mixed_liftCov_sum hx hy]
  simp_rw [iteratedFDeriv_wave_sum hs hd hx a, iteratedFDeriv_wave_sum hs hd hy b]
  exact fourier_pairing hv E D _ _

private lemma apply_bound {m : ℕ} {a : Fin m → R3} (ha : ∀ i, ‖a i‖ ≤ 1)
    {f : R3 → ℂ} {x : R3} {C : ℝ} (h : ‖iteratedFDeriv ℝ m f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m f x a‖ ≤ C := by
  refine ((iteratedFDeriv ℝ m f x).le_opNorm a).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => ha i))).trans h

theorem mixed_bound {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n)) :
    ∃ C > (0:ℝ), ∀ d > (0:ℝ), ∀ v : R3 → ℝ, IntegrableOn v zone →
    ∀ m n : ℕ, m ≤ 10 → n ≤ 10 → ∀ a : Fin m → R3, ∀ b : Fin n → R3,
    (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → ∀ x y : R3,
    |mixed m n a b (liftCov K d (Shell.fourier v)) x y| ≤
      C * (∫ p in zone, |v p| * ‖d⁻¹ • p‖^(m+n)) := by
  obtain ⟨A, ha, h⟩ := wave_bounds hs hr
  refine ⟨A^2 / (2*Real.pi)^3, by positivity, fun d hd v hv m n hm hn a b h₁ h₂ x y => ?_⟩
  have hi : IntegrableOn (fun p => |v p| * ‖d⁻¹ • p‖^(m+n)) zone :=
    IntegrableOn.mul_continuousOn (Integrable.abs hv) (by fun_prop) zone_compact
  rw [mixed_fourier hs hd hv, abs_div, abs_of_pos (by positivity : 0 < (2*Real.pi)^3),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (Integrable.const_mul hi _) (ae_of_all _ fun p => ?_)
  have hw := (h d hd (d⁻¹ • p)).2
  have hx := apply_bound h₁ (hw m hm x).1
  have hy := apply_bound h₂ (hw n hn y).1
  rw [Real.norm_eq_abs, abs_mul, mul_left_comm (A^2), pow_add]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
  rw [norm_mul, Complex.norm_conj, sq, mul_mul_mul_comm A A]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

end ConformalQFT.Lattice.Mesh
