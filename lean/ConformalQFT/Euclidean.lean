import ConformalQFT.EuclideanCovariance
import ConformalPhi4.Point.Distance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The two-point function and strict positivity of its normalization. -/

open ConformalPhi4 MeasureTheory Set
open scoped InnerProductSpace

namespace ConformalQFT

namespace Euclidean
variable {ν : Law} {S : Moments} {Δ : ℝ}

private lemma pair_conf {u : R3} (hu : ‖u‖ = 1) : ![u, (0 : R3)] ∈ Conf (Fin 2) R3 := by
  have h : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Send the ordered unit pair to `(x,y)` by a positive dilation and an isometry. -/
private lemma pair_formula (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    {u : R3} (hu : ‖u‖ = 1) (x y : R3) (hxy : x ≠ y) :
    S 2 ![x,y] = S 2 ![u,0] * ‖x-y‖^(-2*Δ) := by
  let r := ‖x-y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have he : ‖r • u‖ = ‖x-y‖ := by rw [norm_smul_of_nonneg hr.le, hu, mul_one]
  let A := (Submodule.span ℝ {r • u - (x-y)})ᗮ.reflection
  have hA : A (r • u) = x-y := Submodule.reflection_sub he
  let z : Fin 2 → R3 := ![u,0]
  have hz : z ∈ Conf (Fin 2) R3 := pair_conf hu
  have hsz : (fun i => r • z i) ∈ Conf (Fin 2) R3 :=
    (smul_right_injective R3 hr.ne').comp hz
  have hp : (fun i => A (r • z i) + y) = ![x,y] := by
    funext i
    fin_cases i
    · change A (r • u) + y = x
      rw [hA, sub_add_cancel]
    · change A (r • (0 : R3)) + y = y
      simp
  rw [← hp, euclidean hi hs 2 A y _ hsz, scale hi hs 2 r hr _ hz, mul_comm]
  simp [z, r, neg_mul]

/-- A nonpositive two-point function would give zero second moment for a
nonnegative bump that is one at both reference points. -/
private lemma zero_at_unit (hs : HasPointwiseCorrelations ν S) {u : R3} (hu : ‖u‖ = 1)
    (hnp : S 2 ≤ᵐ[volume] 0) : S 2 ![u,0] = 0 := by
  let χ : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : Test := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  let F (x : Fin 2 → R3) := (∏ i, f (x i)) * S 2 x
  have hi : Integrable F := hs.integrable 2 (fun _ => f)
  have hle : F ≤ᵐ[volume] 0 := by
    filter_upwards [hnp] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun _ _ => χ.nonneg) hx
  have hge : 0 ≤ ∫ x, F x := by
    rw [← show (∫ φ, ∏ _i : Fin 2, φ f ∂ν) = ∫ x, F x from hs.moment 2 (fun _ => f)]
    exact integral_nonneg fun φ => by rw [Fin.prod_univ_two]; exact mul_self_nonneg _
  have hzero : F =ᵐ[volume] 0 := by
    apply (integral_eq_iff_of_ae_le hi (integrable_zero _ _ _) hle).mp
    rw [integral_zero']
    exact le_antisymm (integral_nonpos_of_ae hle) hge
  have hc : ContinuousOn F (Conf (Fin 2) R3) := by
    have hprod : Continuous fun x : Fin 2 → R3 => ∏ i, f (x i) :=
      continuous_finsetProd _ fun i _ => f.continuous.comp (continuous_apply i)
    exact hprod.continuousOn.mul (hs.cont 2)
  have he := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hzero) isOpen_conf hc
    continuousOn_const (pair_conf hu)
  have h1 : f u = 1 := χ.one_of_mem_closedBall (by simp [χ, hu])
  have h0 : f 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  simpa [F, Fin.prod_univ_two, h1, h0] using he

/-- If the two-point function vanishes almost everywhere then every marginal
is the Gaussian of mean and variance zero. -/
private lemma nonzero [IsProbabilityMeasure ν] (hs : HasPointwiseCorrelations ν S)
    (hn : NonGaussian ν) (hz : S 2 =ᵐ[volume] 0) : False := by
  obtain ⟨f, hf⟩ := hn
  have hi := hs.integrable_moment 2 (fun _ => f)
  have hm := hs.moment 2 (fun _ => f)
  simp only [Fin.prod_univ_two] at hi hm
  have h0 : ∫ φ, φ f * φ f ∂ν = 0 := by
    rw [hm]
    refine (integral_congr_ae ?_).trans (integral_zero _ ℝ)
    filter_upwards [hz] with x hx
    simp [hx]
  have hsq := (integral_eq_zero_iff_of_nonneg (fun φ : Config => mul_self_nonneg (φ f)) hi).mp h0
  have he : (fun φ : Config => φ f) =ᵐ[ν] (fun _ => (0 : ℝ)) := by
    filter_upwards [hsq] with φ hφ
    simpa using hφ
  apply hf 0 0
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul,
    ProbabilityTheory.gaussianReal_zero_var]

end Euclidean

open ConformalQFT.Euclidean

/-- The two-point law on distinct points, with strictly positive coefficient. -/
theorem two_point {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S) (hn : NonGaussian ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : R3, x ≠ y → S 2 ![x,y] = c * ‖x-y‖^(-2*Δ) := by
  obtain ⟨u, hu⟩ := exists_norm_eq R3 (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨S 2 ![u,0], ?_, pair_formula hi hs hu⟩
  have hae : ∀ᵐ x : Fin 2 → R3, S 2 x = S 2 ![u,0] * ‖x 0 - x 1‖^(-2*Δ) := by
    filter_upwards [Point.ae_conf 2] with x hx
    have he : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    have hxy : x 0 ≠ x 1 := fun h => zero_ne_one (hx h)
    simpa only [he] using pair_formula hi hs hu _ _ hxy
  by_contra! h
  have hnp : S 2 ≤ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    rw [hx]
    exact mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg (norm_nonneg _) _)
  have hz := zero_at_unit hs hu hnp
  apply nonzero hs hn
  filter_upwards [hae] with x hx
  rw [hx, hz, zero_mul]
  rfl

end ConformalQFT
