import ConformalPhi4.WardRealActivity

/-! Reality of the frozen extraction for the marked step. -/
open MeasureTheory Finset Filter
open scoped ComplexConjugate ENNReal Pointwise
namespace ConformalPhi4.BMS.Reality
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {g m : ℂ} {u : StepInput σ hσ}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
variable (hr : RealInput L 0 u) (hs : SupportedOnPolymers L 0 u.R)

lemma remainder_real {n : ℕ} {x y z : ℂ} {v : Fin 3 → ℂ}
    (hg : conj g = g) (hm : conj m = m)
    (hx : conj x = x) (hy : conj y = y) (hz : conj z = z) (hv : ∀ i, conj (v i) = v i)
    (ct : ℝ) (i : Fin 6) :
    conj (remainderCoefficients n g m ct x y z v i) = remainderCoefficients n g m ct x y z v i := by
  fin_cases i <;> simp [remainderCoefficients,← Complex.exp_conj,map_ofNat,hg,hm,hx,hy,hz,hv]

include hr hs in
theorem full_remainder : RealData u.R := by
  intro X φ
  by_cases hx : IsPoly L 0 X
  · exact Complex.conj_eq_iff_im.mpr (hr.2.2.2 X hx φ)
  rw [hs X hx φ,map_zero]

include hr hs in
theorem coeff (e : ℝ) (D : Cov) (μ : Measure Sm) (X) (i : Fin 6) :
    conj (stepRCoef L e D μ u X i) = stepRCoef L e D μ u X i := by
  have h (φ : Field σ hσ X) (n : ℕ) :
      conj (iteratedDeriv n (fun t : ℝ => averagedR μ (fun ζ => restrictSmooth σ hσ X ζ) (u.R X) (t • φ)) 0) =
        iteratedDeriv n (fun t : ℝ => averagedR μ (fun ζ => restrictSmooth σ hσ X ζ) (u.R X) (t • φ)) 0 := by
    refine real_deriv (fun t => ?_) _ _
    rw [averagedR,← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun _ => full_remainder hr hs _ _)
  unfold stepRCoef extractR
  refine remainder_real (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1)
    (h _ _) (h _ _) (h _ _) (fun j => ?_) _ _
  simp only [map_div₀,map_sub,map_ofNat,h]

include hr hs in
theorem frozen (e : ℝ) (D : Cov) (μ : Measure Sm) (W : Finset Blk) (l : Blk) :
    let b := stepF₀ L e D μ u W l
    let r := stepF₁ L e D μ u W l
    conj b = b ∧ ∀ φ, conj (r φ) = r φ := by
  intro b r
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have he := coeff hr hs e D μ
  have hb : conj b = b := by
    simp only [b,stepF₀,extractF₀,wickConstant,map_sum,map_add,map_mul,map_pow,map_ofNat,
      Complex.conj_ofReal,hg,he]
  refine ⟨hb,fun φ => ?_⟩
  have hu : conj (extractF₀ L (scalingDimension e) D (↑((L:ℝ)^e) * u.g) W l (stepRCoef L e D μ u)) =
      extractF₀ L (scalingDimension e) D (↑((L:ℝ)^e) * u.g) W l (stepRCoef L e D μ u) := hb
  simp only [r,stepF₁,extractF₁,extractQ,localExtractR,extractionPolynomial,map_sum,← integral_conj,
    map_add,map_sub,map_mul,map_pow,map_ofNat,Complex.conj_ofReal,hg,he,hu]

end
end ConformalPhi4.BMS.Reality
