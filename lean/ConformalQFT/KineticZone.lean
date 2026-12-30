import ConformalQFT.LatticeDefinitions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier orthogonality on the Brillouin zone with angular frequencies. -/

namespace ConformalQFT.Lattice

open ConformalPhi4 MeasureTheory Set
open scoped Real

noncomputable section

private lemma preimage_zone :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹' zone =
      univ.pi (fun _ => Icc (-π) π) := by
  ext p
  simp [zone, abs_le, forall_and, Pi.le_def]

lemma zone_compact : IsCompact zone := by
  have he : zone = (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' (univ.pi fun _ => Icc (-π) π) := by
    rw [← preimage_zone]
    exact Set.Subset.antisymm (fun p hp => ⟨p.ofLp, hp, rfl⟩) (Set.image_preimage_subset _ _)
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma symbol_bounds (p : R3) : symbol p ∈ Icc (0:ℝ) 12 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    show 1 - Real.cos (p i) ≤ 2 by linarith [Real.neg_one_le_cos (p i)])
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (Real.cos_le_one _)), by unfold symbol; linarith⟩

lemma symbol_continuous : Continuous symbol := by
  unfold symbol
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.sub (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ i)))

def harmonic (z : Site) (p : R3) := Real.cos (∑ i, p i * (z i : ℝ))

lemma harmonic_continuous (z : Site) : Continuous (harmonic z) :=
  Real.continuous_cos.comp (continuous_finsetSum _ fun i _ =>
    (PiLp.continuous_apply 2 _ i).mul continuous_const)

@[simp] lemma harmonic_zero (p : R3) : harmonic 0 p = 1 := by simp [harmonic]

def axis (i : Fin 3) : Site := Pi.single i 1

lemma axis_ne (i : Fin 3) : axis i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [axis] at this

lemma axis_phase (i : Fin 3) (p : R3) : ∑ j, p j * (axis i j : ℝ) = p i := by
  simp [axis, Pi.single_apply]

private lemma integral_character (k : ℤ) :
    (∫ x in Icc (-π) π, Complex.exp ((k:ℂ) * Complex.I * x)) =
      if k = 0 then (↑(2 * π) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hk
  · subst k
    simp [intervalIntegral.integral_const, Complex.real_smul]
    ring
  · have hc : (k:ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc,
      show (k:ℂ) * Complex.I * π = (k:ℂ) * Complex.I * ↑(-π) +
        k * (2 * (π:ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private def wave (z : Site) (p : R3) : ℂ :=
  ∏ i, Complex.exp ((z i : ℂ) * Complex.I * p i)

private lemma integral_wave (z : Site) :
    (∫ p in zone, wave z p) = if z = 0 then (↑((2 * π)^3 : ℝ) : ℂ) else 0 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding,
    preimage_zone, volume_pi, Measure.restrict_pi_pi]
  unfold wave
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp ((z i:ℂ) * Complex.I * x))]
  simp_rw [integral_character]
  split_ifs with hz
  · subst z
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma integral_harmonic (z : Site) :
    (∫ p in zone, harmonic z p) = if z = 0 then (2 * π)^3 else 0 := by
  have hw : Continuous (wave z) := by
    unfold wave
    exact continuous_finsetProd _ fun i _ =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)))
  have he (p : R3) : harmonic z p = (wave z p).re := by
    rw [harmonic, wave, ← Complex.exp_sum, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    rw [Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  have hi := integral_re (hw.continuousOn.integrableOn_compact zone_compact (μ := volume))
  rw [integral_wave] at hi
  simpa only [RCLike.re_to_complex, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re] using hi

lemma zone_integral_one : (∫ _ : R3 in zone, (1:ℝ)) = (2 * π)^3 := by
  simpa using integral_harmonic 0

lemma zone_integral_symbol : (∫ p in zone, symbol p) = 6 * (2 * π)^3 := by
  have hi (i : Fin 3) := (harmonic_continuous (axis i)).continuousOn.integrableOn_compact
    zone_compact (μ := volume)
  have he (p : R3) : symbol p = 2 * ∑ i, (1 - harmonic (axis i) p) := by
    simp only [symbol, harmonic, axis_phase]
  have hc : IntegrableOn (fun _ => (1:ℝ)) zone :=
    continuous_const.continuousOn.integrableOn_compact zone_compact
  have hd (i : Fin 3) : IntegrableOn (fun p => 1 - harmonic (axis i) p) zone := hc.sub (hi i)
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hd i)]
  simp only [integral_sub hc (hi _), zone_integral_one, integral_harmonic, if_neg (axis_ne _),
    sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end
end ConformalQFT.Lattice
