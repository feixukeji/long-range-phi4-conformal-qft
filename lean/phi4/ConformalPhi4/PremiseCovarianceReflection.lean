import ConformalPhi4.PremiseCovarianceModel
import ConformalPhi4.BMSGaussianSymmetry

/-! Coordinate reflections of the normalized covariance kernels. -/

open MeasureTheory Set

namespace ConformalPhi4.Flow.FC

open BMS

private noncomputable def reflectMeasurableEquiv (i : Fin 3) : E3 ≃ᵐ E3 where
  toFun := reflectE i
  invFun := reflectE i
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]
  measurable_toFun := measurable_pi_lambda _ fun j => by
    change Measurable (fun x : E3 => reflectE i x j)
    by_cases h : j = i
    · simp only [reflectE_apply, if_pos h]
      change Measurable (-(fun x : E3 => x j))
      exact (measurable_pi_apply j).neg
    · simpa only [reflectE_apply, if_neg h] using (measurable_pi_apply j : Measurable fun x : E3 => x j)
  measurable_invFun := measurable_pi_lambda _ fun j => by
    change Measurable (fun x : E3 => reflectE i x j)
    by_cases h : j = i
    · simp only [reflectE_apply, if_pos h]
      change Measurable (-(fun x : E3 => x j))
      exact (measurable_pi_apply j).neg
    · simpa only [reflectE_apply, if_neg h] using (measurable_pi_apply j : Measurable fun x : E3 => x j)

private theorem reflect_volume_preserving (i : Fin 3) : MeasurePreserving (reflectMeasurableEquiv i) := by
  apply volume_preserving_pi (f := fun j t => if j = i then -(t : ℝ) else t)
  intro j
  by_cases h : j = i
  · simpa only [if_pos h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [if_neg h]
    exact MeasurePreserving.id (volume : Measure ℝ)

private theorem reflectE_smul (i : Fin 3) (a : ℝ) (x : E3) : reflectE i (a • x) = a • reflectE i x := by
  funext j
  by_cases h : j = i <;> simp [h, Pi.smul_apply, smul_eq_mul]

private theorem reflectE_sub (i : Fin 3) (x y : E3) : reflectE i (x - y) = reflectE i x - reflectE i y := by
  funext j
  by_cases h : j = i <;> simp [h, Pi.sub_apply] <;> ring

private theorem reflectE_neg (i : Fin 3) (y : E3) : reflectE i (-y) = -reflectE i y := by
  funext j
  by_cases h : j = i <;> simp [h, Pi.neg_apply]

private theorem g_reflect (D : CD) (hR : Rad (D.g : E3 → ℝ)) (i : Fin 3) (x : E3) :
    (D.g : E3 → ℝ) (reflectE i x) = (D.g : E3 → ℝ) x := by
  apply hR
  change eu (WithLp.ofLp (reflectCoord i (WithLp.toLp 2 x))) = eu (WithLp.ofLp (WithLp.toLp 2 x))
  simp only [eu_ofLp, norm_reflectCoord]
  exact (eu_ofLp (WithLp.toLp 2 x : R3)).symm

private theorem rho_reflect {D : CD} {ρ : Mollifier R3} {ℓ : ℝ} (hρ : RhoOf D ρ ℓ) (i : Fin 3) (x : E3) :
    (D.ρ : E3 → ℝ) (reflectE i x) = (D.ρ : E3 → ℝ) x := by
  change (D.ρ : E3 → ℝ) (WithLp.ofLp (reflectCoord i (WithLp.toLp 2 x))) =
    (D.ρ : E3 → ℝ) (WithLp.ofLp (WithLp.toLp 2 x))
  rw [hρ, hρ]
  congr 1
  change ρ.toFun (ℓ • reflectCoordIso i (WithLp.toLp 2 x)) = ρ.toFun (ℓ • WithLp.toLp 2 x)
  rw [← map_smul]
  exact ρ.invariant (reflectCoordIso i) _

private theorem shellKernel_reflect (D : CD) (hR : Rad (D.g : E3 → ℝ)) {ρ : Mollifier R3} {ℓ : ℝ}
    (hρ : RhoOf D ρ ℓ) (i : Fin 3) (τ : ℝ) (x : E3) :
    (D.S τ : E3 → ℝ) (reflectE i x) = (D.S τ : E3 → ℝ) x := by
  rw [shellKernel_eq, shellKernel_eq, Cov141.sm, Cov141.sm]
  apply congrArg (τ ^ (-D.Δ - 2) * ·)
  rw [← (reflect_volume_preserving i).integral_comp' (g := fun y : E3 =>
    (D.ρ : E3 → ℝ) y * (D.g : E3 → ℝ) (τ⁻¹ • reflectE i x - τ⁻¹ • y))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change (D.ρ : E3 → ℝ) (reflectE i y) * (D.g : E3 → ℝ)
    (τ⁻¹ • reflectE i x - τ⁻¹ • reflectE i y) = _
  rw [rho_reflect hρ, ← reflectE_smul, ← reflectE_smul, ← reflectE_sub, g_reflect D hR]

private theorem shellPair_reflect (D : CD) (hR : Rad (D.g : E3 → ℝ)) {ρ : Mollifier R3} {ℓ : ℝ}
    (hρ : RhoOf D ρ ℓ) (i : Fin 3) (τ : ℝ) (x : E3) :
    (∫ y : E3, (D.S τ : E3 → ℝ) (reflectE i x - y) * (D.S τ : E3 → ℝ) (-y)) =
      ∫ y : E3, (D.S τ : E3 → ℝ) (x - y) * (D.S τ : E3 → ℝ) (-y) := by
  rw [← (reflect_volume_preserving i).integral_comp' (g := fun y : E3 =>
    (D.S τ : E3 → ℝ) (reflectE i x - y) * (D.S τ : E3 → ℝ) (-y))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change (D.S τ : E3 → ℝ) (reflectE i x - reflectE i y) * (D.S τ : E3 → ℝ) (-reflectE i y) = _
  rw [← reflectE_sub, ← reflectE_neg, shellKernel_reflect D hR hρ, shellKernel_reflect D hR hρ]

/-- The fluctuation covariance is invariant under each normalized coordinate reflection. -/
theorem noiseGamma_reflect (D : CD) (hR : Rad (D.g : E3 → ℝ)) {ρ : Mollifier R3} {ℓ : ℝ}
    (hρ : RhoOf D ρ ℓ) (L j : ℕ) (i : Fin 3) (x : E3) :
    noiseGamma D L j (reflectE i x) = noiseGamma D L j x := by
  unfold noiseGamma
  dsimp only
  apply congrArg (((L : ℝ) ^ j) ^ (2 * D.Δ) * ·)
  refine setIntegral_congr_fun (CD.Tl_meas j) fun τ _ => ?_
  rw [← reflectE_smul]
  exact shellPair_reflect D hR hρ i τ _

/-- The concrete Wick covariances have the same three spatial reflection symmetries. -/
theorem noiseCovariance_reflect (D : CD) (hR : Rad (D.g : E3 → ℝ)) {ρ : Mollifier R3} {ℓ : ℝ}
    (hρ : RhoOf D ρ ℓ) (L j : ℕ) (i : Fin 3) (x : E3) :
    noiseCovariance D L j (reflectE i x) = noiseCovariance D L j x := by
  let r := (L : ℝ) ^ j
  let T := Ioi (covarianceLower L j)
  let f (z : E3) (p : ℝ × E3) := D.kS [] (r • z) p * D.kS [] 0 p
  have hf (z : E3) : Integrable (f z) ((volume : Measure ℝ).restrict T |>.prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E3)), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    exact ((D.kS_mem [] (r • z)).integrable_mul (D.kS_mem [] 0)).integrableOn
  change r ^ (2 * D.Δ) * (∫ p in T ×ˢ (univ : Set E3), f (reflectE i x) p) =
    r ^ (2 * D.Δ) * (∫ p in T ×ˢ (univ : Set E3), f x p)
  apply congrArg (r ^ (2 * D.Δ) * ·)
  simp_rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ (hf _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  by_cases hτ : 0 < τ
  · simp only [f, CD.kS, if_pos hτ, pw_nil, zero_sub, ← reflectE_smul]
    exact shellPair_reflect D hR hρ i τ _
  · simp [f, CD.kS, hτ]

end ConformalPhi4.Flow.FC
