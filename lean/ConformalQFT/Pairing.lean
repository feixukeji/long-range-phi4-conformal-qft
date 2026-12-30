import ConformalQFT.PairingMoments
import ConformalPhi4.Determined
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Exclusion of the centered generalized free field by its pairing recursion. -/

open MeasureTheory ConformalPhi4
open scoped NNReal

namespace ConformalQFT

namespace Pairing
open ProbabilityTheory

/-- Differentiating `G' = v t G` at zero gives the Gaussian moment recursion,
including the degenerate Gaussian of variance zero. -/
private lemma gaussian_recurrence (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (n+2) ∂gaussianReal 0 v =
      ((n : ℝ)+1) * v * ∫ x, x ^ n ∂gaussianReal 0 v := by
  let G : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  have hm (k : ℕ) : ∫ x, x ^ k ∂gaussianReal 0 v = iteratedDeriv k G 0 := by
    have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) k
    rw [mgf_id_gaussianReal] at h
    simpa only [zero_mul, zero_add, Pi.pow_apply, id_eq, G] using h.symm
  have hd : deriv G = fun t => (v : ℝ) * (t * G t) := by
    funext t
    unfold G
    rw [deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
      DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
      Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  rw [hm, hm, iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (by fun_prop) (by unfold G; fun_prop)]
  simp_rw [iteratedDeriv_fun_id_zero]
  rw [Finset.sum_eq_single 1]
  · simp; ring
  · intro i _ hi; simp [hi]
  · simp

private lemma law_of_moments {ν : Law} [IsProbabilityMeasure ν]
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (f : Test) (v : ℝ≥0)
    (hm : ∀ n : ℕ, ∫ φ, φ f ^ n ∂ν = ∫ x, x ^ n ∂gaussianReal 0 v) :
    ν.map (fun φ => φ f) = gaussianReal 0 v := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hX := (FieldBorel.cont_ev f).measurable
  have h1 : Integrable (fun φ => Real.exp (t * φ f)) ν := by
    simpa only [map_smul, smul_eq_mul] using he (t • f)
  have h2 : Integrable (fun φ => Real.exp (-(t * φ f))) ν := by
    simpa only [map_smul, smul_eq_mul, neg_mul] using he ((-t) • f)
  have hg1 : Integrable (fun x => Real.exp (t * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal t
  have hg2 : Integrable (fun x => Real.exp (-(t * x))) (gaussianReal 0 v) := by
    simpa only [neg_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-t)
  rw [charFun_apply_real, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  simp_rw [← Complex.ofReal_mul]
  symm
  refine Determined.char_eq (X := fun φ : Config => t * φ f) (X' := fun x : ℝ => t * x)
    (hX.const_mul t) (measurable_id'.const_mul t) h1 h2
    (Determined.moments_of_exp (measurable_id'.const_mul t) hg1 hg2)
    (Determined.moments_of_exp (hX.const_mul t) h1 h2) ?_
  intro n
  simp only [mul_pow, integral_const_mul, hm]

end Pairing

/-- A non-Gaussian law with finite Laplace integrals cannot obey the centered
pairing formula even if it is only prescribed at separated points. -/
theorem no_pairing {ν : Law} [IsProbabilityMeasure ν] {S : Moments}
    (hs : HasPointwiseCorrelations ν S) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hn : NonGaussian ν) :
    ¬ ((∀ x, S 1 x = 0) ∧ ∀ (n : ℕ) (x : Fin (n+2) → R3), x ∈ Conf (Fin (n+2)) R3 →
      S (n+2) x = ∑ i : Fin (n+1), S 2 ![x 0, x i.succ] *
        S n (fun j => x (i.succAbove j).succ)) := by
  rintro ⟨h1, hp⟩
  obtain ⟨f, hf⟩ := hn
  let v : ℝ≥0 := ⟨∫ φ, φ f ^ 2 ∂ν, integral_nonneg fun φ => sq_nonneg _⟩
  apply hf 0 v
  refine Pairing.law_of_moments he f v fun n => ?_
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Pairing.centered hs h1 f]
  | more n ih _ =>
    rw [Pairing.recurrence hs f n (hp n), Pairing.gaussian_recurrence v n, ih]
    rfl

end ConformalQFT
