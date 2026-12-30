import ConformalQFT.ShellMass
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Fourier support of a line restriction and its square. The restriction
identity follows by testing against Schwartz functions and applying Fubini. -/

namespace ConformalQFT.Lattice.Shell.Line

open MeasureTheory Set ConformalPhi4
open scoped FourierTransform SchwartzMap Real InnerProductSpace

noncomputable section

private def osc (v : ℝ) := Complex.exp (↑(-2 * π * v) * Complex.I)

private lemma osc_add (u v : ℝ) : osc (u + v) = osc u * osc v := by
  unfold osc
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma osc_norm (v : ℝ) : ‖osc v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma transform (g : 𝓢(ℝ,ℂ)) (w : ℝ) :
    𝓕 g w = ∫ u : ℝ, osc (u*w) * g u := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, osc, mul_assoc]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `v` is the direction with its scale included; `b` is the transverse shift. -/
private lemma transfer (H : 𝓢(V,ℂ)) (v b : V) (g : 𝓢(ℝ,ℂ)) (w : ℝ) :
    (∫ u : ℝ, osc (u*w) * (𝓕 H (u • v + b) * g u)) =
      ∫ y : V, (osc ⟪y,b⟫_ℝ * H y) * 𝓕 g (w + ⟪y,v⟫_ℝ) := by
  let A (u : ℝ) (y : V) := osc (u*w) * (osc ⟪y,u • v + b⟫_ℝ * H y * g u)
  have ha : Integrable (Function.uncurry A) (volume.prod volume) := by
    refine (g.integrable.norm.mul_prod H.integrable.norm).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hc : Continuous (Function.uncurry A) := by
        unfold Function.uncurry A osc
        fun_prop
      exact hc.aestronglyMeasurable
    · simp only [Function.uncurry, A, norm_mul, osc_norm, one_mul, mul_comm]
      exact le_rfl
  calc
    _ = ∫ u : ℝ, ∫ y : V, A u y := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp only [A, osc, smul_eq_mul, integral_const_mul, integral_mul_const]
    _ = ∫ y : V, ∫ u : ℝ, A u y := integral_integral_swap (f := A) ha
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [transform, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [A, inner_add_right, real_inner_smul_right, mul_add, osc_add]
      ring

variable {H : 𝓢(V,ℂ)} {v b : V} {g : 𝓢(ℝ,ℂ)} {R : ℝ}

/-- The inverse transform is supported on the projection of the support
onto the direction `v` (here bounded by `R`). -/
lemma inverse_support (hH : ∀ y, H y ≠ 0 → |⟪y,v⟫_ℝ| ≤ R)
    (hg : ∀ u : ℝ, g u = 𝓕 H (u • v + b)) {w : ℝ} (hw : R < |w|) : 𝓕⁻ g w = 0 := by
  let U := {u : ℝ | R < |u|}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_abs
  have he : (fun w : ℝ => 𝓕⁻ g w) =ᵐ[volume.restrict U] (fun _ => (0:ℂ)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet]
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((𝓕⁻ g).integrable.locallyIntegrable.locallyIntegrableOn U) ?_
    intro φ hφ hc hsub
    let ψ : 𝓢(ℝ,ℂ) := toC (hc.toSchwartzMap hφ)
    have hψ (u : ℝ) : ψ u = (φ u : ℂ) := rfl
    calc
      _ = ∫ u, 𝓕⁻ g u * ψ u := by
        simp only [hψ, Complex.real_smul, mul_comm]
      _ = ∫ u, g u * 𝓕⁻ ψ u := SchwartzMap.integral_fourierInv_mul_eq g ψ
      _ = ∫ y : V, (osc ⟪y,b⟫_ℝ * H y) * ψ ⟪y,v⟫_ℝ := by
        simpa only [hg, FourierTransform.fourier_fourierInv_eq, mul_zero, zero_add,
          show osc 0 = 1 by simp [osc], one_mul] using transfer H v b (𝓕⁻ ψ) 0
      _ = 0 := by
        refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
        dsimp only [Pi.zero_apply]
        by_cases hy : H y = 0
        · rw [hy, mul_zero, zero_mul]
        · have hz : φ ⟪y,v⟫_ℝ = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => (not_lt.mpr (hH y hy)) (hsub h)
          rw [hψ, hz, Complex.ofReal_zero, mul_zero]
  exact Measure.eqOn_open_of_ae_eq he ho (𝓕⁻ g).continuous.continuousOn
    continuous_const.continuousOn hw

def square (g : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) g.hasTemperateGrowth g

lemma square_apply (g : 𝓢(ℝ,ℂ)) (u : ℝ) : square g u = g u * g u := rfl

lemma square_support (hH : ∀ y, H y ≠ 0 → |⟪y,v⟫_ℝ| ≤ R)
    (hg : ∀ u : ℝ, g u = 𝓕 H (u • v + b)) {w : ℝ} (hw : 2*R < |w|) :
    𝓕 (square g) w = 0 := by
  have he (u : ℝ) : square g u = 𝓕 H (u • v + b) * g u := by
    rw [square_apply, ← hg]
  rw [transform]
  simp_rw [he]
  rw [transfer]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : H y = 0
  · rw [hy, mul_zero, zero_mul]
  have hw' : R < |-(w + ⟪y,v⟫_ℝ)| := by
    rw [abs_neg]
    have ht := abs_sub (w + ⟪y,v⟫_ℝ) ⟪y,v⟫_ℝ
    rw [add_sub_cancel_right] at ht
    linarith [hH y hy]
  have hz := inverse_support hH hg hw'
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    ← SchwartzMap.fourier_coe] at hz
  rw [hz, mul_zero]

end
end ConformalQFT.Lattice.Shell.Line
