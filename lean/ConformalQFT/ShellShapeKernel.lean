import ConformalQFT.ShellContinuum
import ConformalQFT.ShellDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The one-dimensional spectral weight as a positive mixture of exponentials.
The angular-frequency cosine transform of an exponential is the Poisson kernel.
The resulting position weight is locally integrable for `1/2 < s < 1`. -/

namespace ConformalQFT.Lattice.Shell.Shape

open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap FourierTransform InnerProductSpace

noncomputable section

variable {s t q y : ℝ}

def factor (s : ℝ) := 2 * coeff s / Real.Gamma (2*s-1)
def mix (s q : ℝ) := factor s * q^(2*s-1-1)
def poisson (q y : ℝ) := q / (y^2 + q^2)
def kernel (s y : ℝ) := (factor s / (2 * coeff (1-s))) * (y^2)^(-(1-s))

lemma exponent (hs : s ∈ Ioo (1/2:ℝ) 1) : s ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hs.1], hs.2⟩

lemma factor_pos (hs : s ∈ Ioo (1/2:ℝ) 1) : 0 < factor s :=
  div_pos (mul_pos two_pos (coeff_pos (exponent hs))) (Real.Gamma_pos_of_pos (by linarith [hs.1]))

lemma mix_pos (hs : s ∈ Ioo (1/2:ℝ) 1) (hq : 0 < q) : 0 < mix s q :=
  mul_pos (factor_pos hs) (Real.rpow_pos_of_pos hq _)

lemma kernel_nonneg (hs : s ∈ Ioo (1/2:ℝ) 1) (y : ℝ) : 0 ≤ kernel s y :=
  mul_nonneg (div_nonneg (factor_pos hs).le
    (mul_pos two_pos (coeff_pos (complement (exponent hs)))).le) (Real.rpow_nonneg (sq_nonneg _) _)

lemma kernel_locally (hs : s ∈ Ioo (1/2:ℝ) 1) : LocallyIntegrable (kernel s) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := factor s / (2 * coeff (1-s)))
    (α := 2 * (1-s)) (by simp) (by simp; linarith [hs.1]) (ae_of_all _ fun y => ?_)
    (show Measurable (kernel s) by unfold kernel; fun_prop).aestronglyMeasurable
  rw [Real.norm_of_nonneg (kernel_nonneg hs y), kernel,
    show -(2 * (1-s)) = (↑(2:ℕ):ℝ) * (-(1-s)) by push_cast; ring,
    Real.rpow_natCast_mul (norm_nonneg y), Real.norm_eq_abs, sq_abs]

lemma flat_eq (s : ℝ) (ht : 0 < t) : flat s t = 2 * coeff s * t^(1-2*s) := by
  rw [flat, ← Real.rpow_two t, ← Real.rpow_mul ht.le, sub_eq_add_neg,
    Real.rpow_add ht, Real.rpow_one, ← mul_neg]
  ring

lemma flat_mix (hs : s ∈ Ioo (1/2:ℝ) 1) (ht : 0 < t) :
    (∫ q in Ioi 0, mix s q * Real.exp (-(t*q))) = flat s t := by
  have ha : 0 < 2*s-1 := by linarith [hs.1]
  simp only [mix, mul_assoc, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht]
  rw [factor, flat_eq s ht, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
  have hn := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

lemma kernel_mix (hs : s ∈ Ioo (1/2:ℝ) 1) (hy : y ≠ 0) :
    (∫ q in Ioi 0, mix s q * poisson q y) = kernel s y ∧
      IntegrableOn (fun q => mix s q * poisson q y) (Ioi 0) := by
  have hs' := complement (exponent hs)
  have hc := coeff_pos hs'
  let c := factor s / (2 * coeff (1-s))
  have he : EqOn (fun q => mix s q * poisson q y)
      (fun q => c * (flat (1-s) q / (radial |y| q)^2)) (Ioi 0) := by
    intro q hq
    have hq' : 0 < q := hq
    dsimp only [mix, poisson, c, radial]
    rw [flat_eq _ hq', sq_abs, Real.sq_sqrt (by positivity),
      show 1 - 2 * (1-s) = (2*s-1-1) + 1 by ring, Real.rpow_add_one hq'.ne']
    field_simp
  obtain ⟨hi, hv⟩ := flat_integral hs' (abs_pos.mpr hy)
  refine ⟨?_, IntegrableOn.congr_fun (Integrable.const_mul hi c) he.symm measurableSet_Ioi⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, hv, sq_abs]
  rfl

lemma laplace_cos (hq : 0 < q) (y : ℝ) :
    (∫ t in Ioi 0, Real.exp (-(t*q)) * Real.cos (t*y)) = poisson q y := by
  let a := -(q:ℂ) + (y:ℂ)*Complex.I
  have ha : a.re < 0 := by simp [a, hq]
  have h := integral_re (integrableOn_exp_mul_complex_Ioi ha 0)
  rw [integral_exp_mul_complex_Ioi ha 0] at h
  simp only [RCLike.re_to_complex, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_zero,
    Complex.exp_zero, Complex.div_re, Complex.normSq_apply] at h
  simpa [a, poisson, sq, mul_comm, neg_mul, add_comm] using h

lemma profile_integrable (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioo (1/2:ℝ) 1) (r : ℝ) :
    IntegrableOn (fun t => flat s t * F (radial r t)^2) (Ioi 0) := by
  obtain ⟨C, hc, hC⟩ := profile_sq_decay F 2
  have hi := (flat_integral (exponent hs) one_pos).1
  have hm : Measurable (fun t => flat s t * F (radial r t)^2) := by
    have := F.continuous.measurable
    unfold flat radial
    fun_prop
  refine Integrable.mono' (Integrable.mul_const hi C) hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht' : 0 < t := ht
  have hf := flat_pos (exponent hs) ht'
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hf.le
  have h₀ : 0 ≤ radial r t := Real.sqrt_nonneg _
  have h₁ : (radial 1 t)^2 = 1 + t^2 := by rw [radial, Real.sq_sqrt (by positivity), one_pow]
  have h₂ : (radial r t)^2 = r^2 + t^2 := Real.sq_sqrt (by positivity)
  rw [h₁, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : 1 + t^2 ≤ (1 + radial r t)^2)
    (sq_nonneg _)).trans (hC _ h₀)

end
end ConformalQFT.Lattice.Shell.Shape
