import ConformalPhi4.PremiseNoiseLaw

/-! Covariance split and bare Wick constant for the concrete noise. -/

open MeasureTheory Set
open scoped ENNReal

namespace ConformalPhi4.Flow.FC

/-- The bare layer includes the entire positive scale axis. -/
def covarianceLower (L i : ℕ) : ℝ := if i = 0 then 0 else (L : ℝ) ^ i

/-- The normalized Wick covariance of all the layers at and above i. -/
noncomputable def noiseCovariance (D : CD) (L i : ℕ) (z : E3) : ℝ :=
  let r := (L : ℝ) ^ i
  r ^ (2 * D.Δ) * ∫ p in Ioi (covarianceLower L i) ×ˢ (univ : Set E3),
    D.kS [] (r • z) p * D.kS [] 0 p

theorem noiseGamma_integral_pair (D : CD) {L : ℕ} (hL : 0 < L) (i : ℕ) (z : E3) :
    noiseGamma D L i z = ((L : ℝ) ^ i) ^ (2 * D.Δ) *
      ∫ p in CD.Tl L i ×ˢ (univ : Set E3), D.kS [] ((L : ℝ) ^ i • z) p * D.kS [] 0 p := by
  let r := (L : ℝ) ^ i
  let f : ℝ × E3 → ℝ := fun p => D.kS [] (r • z) p * D.kS [] 0 p
  change _ = r ^ (2 * D.Δ) * ∫ p in CD.Tl L i ×ˢ (univ : Set E3), f p
  have hf : IntegrableOn f (CD.Tl L i ×ˢ (univ : Set E3)) :=
    ((D.kS_mem [] (r • z)).integrable_mul (D.kS_mem [] 0)).integrableOn
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hf]
  change r ^ (2 * D.Δ) * (∫ τ in CD.Tl L i, ∫ y : E3,
    (D.S τ : E3 → ℝ) (r • z - y) * (D.S τ : E3 → ℝ) (-y)) = _
  apply congrArg (r ^ (2 * D.Δ) * ·)
  refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
  simp [f, CD.kS, CD.Tl_pos hL hτ, r]

/-- The concrete covariance is split into this fluctuation shell and the next Wick covariance. -/
theorem noiseCovariance_split (D : CD) {L : ℕ} (hL : 1 ≤ L) (i : ℕ) (z : E3) :
    noiseCovariance D L i z = noiseGamma D L i z +
      (L : ℝ) ^ (-(2 * D.Δ)) * noiseCovariance D L (i + 1) ((L : ℝ)⁻¹ • z) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlarge : (1 : ℝ) ≤ L := by exact_mod_cast hL
  let r := (L : ℝ) ^ i
  let r' := (L : ℝ) ^ (i + 1)
  have hrr : r' = r * L := pow_succ _ _
  have hr : 0 < r := pow_pos hp _
  have hr' : 0 < r' := pow_pos hp _
  have hscale : r' • ((L : ℝ)⁻¹ • z) = r • z := by rw [hrr, smul_smul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  have hpow : (L : ℝ) ^ (-(2 * D.Δ)) * r' ^ (2 * D.Δ) = r ^ (2 * D.Δ) := by
    rw [hrr, Real.mul_rpow hr.le hp.le, mul_left_comm, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one]
  have ht : CD.Tl L i = Ioc (covarianceLower L i) r' := by
    by_cases hi : i = 0 <;> simp [CD.Tl, covarianceLower, r', hi]
  have hle : covarianceLower L i ≤ r' := by
    by_cases hi : i = 0
    · simpa [covarianceLower, hi] using hr'.le
    · simpa [covarianceLower, hi, hrr, r] using le_mul_of_one_le_right hr.le hlarge
  let f : ℝ × E3 → ℝ := fun p => D.kS [] (r • z) p * D.kS [] 0 p
  have hf : Integrable f volume := (D.kS_mem [] (r • z)).integrable_mul (D.kS_mem [] 0)
  rw [noiseGamma_integral_pair D (by omega : 0 < L) i z]
  change r ^ (2 * D.Δ) * (∫ p in Ioi (covarianceLower L i) ×ˢ univ, f p) =
    r ^ (2 * D.Δ) * (∫ p in CD.Tl L i ×ˢ univ, f p) +
      (L : ℝ) ^ (-(2 * D.Δ)) * (r' ^ (2 * D.Δ) *
        ∫ p in Ioi (covarianceLower L (i + 1)) ×ˢ univ,
          D.kS [] (r' • ((L : ℝ)⁻¹ • z)) p * D.kS [] 0 p)
  rw [hscale, show covarianceLower L (i + 1) = r' by simp [covarianceLower, r'],
    ← mul_assoc, hpow, ← mul_add]
  congr 1
  have hdisj : Disjoint (Ioc (covarianceLower L i) r' ×ˢ (univ : Set E3)) (Ioi r' ×ˢ (univ : Set E3)) :=
    disjoint_left.2 fun _ ha hb => (not_lt_of_ge ha.1.2) hb.1
  rw [ht, ← setIntegral_union hdisj (measurableSet_Ioi.prod MeasurableSet.univ) hf.integrableOn hf.integrableOn,
    ← union_prod, Ioc_union_Ioi_eq_Ioi hle]

/-- The zeroth Wick variance is the full positive-scale white noise variance. -/
theorem noiseCovariance_zero_origin (D : CD) (L : ℕ) :
    noiseCovariance D L 0 0 = ∫ p : ℝ × E3, D.kS [] 0 p ^ 2 := by
  simp only [noiseCovariance, covarianceLower, pow_zero, one_smul, Real.one_rpow, one_mul, pow_two]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hτ : ¬ 0 < p.1 := fun ht => hp ⟨ht, mem_univ _⟩
  simp [CD.kS, hτ]

/-- Bare Wick matching for the zeroth covariance of the concrete flow. -/
theorem noiseCovariance_zero_wick {D : CD} (L : ℕ) {ρ : Mollifier R3} {a ℓ : ℝ}
    (ha : 0 < a) (hℓ : 0 < ℓ) (hρ : RhoOf D ρ ℓ) (hR : Rad (D.g : E3 → ℝ)) (hN : D.Nrm) :
    noiseCovariance D L 0 0 = (a * ℓ) ^ (2 * D.Δ) * ρ.wickConst D.Δ ha :=
  (noiseCovariance_zero_origin D L).trans (bare_wick_of_normalized_cd ha hℓ hρ hR hN)

end ConformalPhi4.Flow.FC
