import ConformalQFT.Definitions
import ConformalQFT.TemperedBound
import Mathlib.Analysis.PSeries

/-! Extension of the correlation densities to tempered distributions on the
full complex Schwartz space of configurations. -/

open ConformalPhi4 MeasureTheory
open scoped SchwartzMap

namespace ConformalQFT

namespace Tempered

/-- Summing the polynomial ball bound over unit shells costs two extra powers. -/
private lemma weighted_integrable {ν : Law} {S : Moments}
    (hs : HasPointwiseCorrelations ν S) (n : ℕ) :
    ∃ k : ℕ, Integrable (fun x => ((1 + ‖x‖)^k)⁻¹ * ‖S n x‖) := by
  obtain ⟨d, C, hC, hB⟩ := ball_bound hs n
  let W (x : Fin n → R3) := ((1 + ‖x‖)^(d+2))⁻¹ * ‖S n x‖
  let A (i : ℕ) := {x : Fin n → R3 | (i : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ i + 1}
  have hcov : ⋃ i, A i = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
  have hm : AEStronglyMeasurable W volume :=
    (show Continuous (fun x : Fin n → R3 => ((1+‖x‖)^(d+2))⁻¹) by
      fun_prop (disch := intro x; positivity)).aestronglyMeasurable.mul (measurable_corr hs n).norm
  have hA (i : ℕ) : IntegrableOn W (A i) ∧
      ∫ x in A i, ‖W x‖ ≤ C * (((i : ℝ)+1)^2)⁻¹ := by
    let R := (i : ℝ) + 1
    have hr : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hr0 : 0 < R := zero_lt_one.trans_le hr
    obtain ⟨hi, hb⟩ := hB R hr
    have hsub : A i ⊆ {x | ‖x‖ ≤ R} := fun _ hx => hx.2
    have ha : MeasurableSet (A i) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hdom := (hi.mono_set hsub).norm.const_mul (R^(d+2))⁻¹
    have hle : ∀ᵐ x ∂volume.restrict (A i), ‖W x‖ ≤ (R^(d+2))⁻¹ * ‖S n x‖ := by
      filter_upwards [ae_restrict_mem ha] with x hx
      unfold W
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le (by
        unfold R; rw [add_comm]; exact add_le_add_right hx.1 _) _)
    have hiW := hdom.mono' hm.restrict hle
    refine ⟨hiW, (integral_mono_ae hiW.norm hdom hle).trans ?_⟩
    rw [integral_const_mul]
    have hmass := (setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans hb
    refine (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (R^(d+2))⁻¹)).trans_eq ?_
    change (R^(d+2))⁻¹ * (C * R^d) = C * (R^2)⁻¹
    rw [pow_add]
    field_simp
  have hsum : Summable (fun i : ℕ => (((i : ℝ) + 1)^2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  refine ⟨d+2, ?_⟩
  change Integrable W
  rw [← integrableOn_univ, ← hcov]
  exact integrableOn_iUnion_of_summable_integral_norm (fun i => (hA i).1)
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => (hA i).2) (hsum.mul_left C))

end Tempered

/-- Absolute integrability on real product tests already suffices for temperedness
of the correlation densities on arbitrary complex Schwartz tests. -/
theorem tempered_of_correlations {ν : Law} {S : Moments}
    (hs : HasPointwiseCorrelations ν S) (n : ℕ) :
    (∀ f : 𝓢(Fin n → R3, ℂ), Integrable (fun x => f x * (S n x : ℂ))) ∧
    ∃ T : 𝓢(Fin n → R3, ℂ) →L[ℂ] ℂ, ∀ f, T f = ∫ x, f x * (S n x : ℂ) := by
  obtain ⟨k, hW⟩ := Tempered.weighted_integrable hs n
  let W (x : Fin n → R3) := ((1 + ‖x‖)^k)⁻¹ * ‖S n x‖
  let s : Finset (ℕ × ℕ) := Finset.Iic (k, 0)
  let p := s.sup (schwartzSeminormFamily ℂ (Fin n → R3) ℂ)
  have hle (f : 𝓢(Fin n → R3, ℂ)) (x) :
      ‖f x * (S n x : ℂ)‖ ≤ (2^k * p f) * W x := by
    rw [norm_mul, Complex.norm_real]
    unfold W
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (k,0)) (k := k) (n := 0) le_rfl le_rfl f x
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hi (f : 𝓢(Fin n → R3, ℂ)) : Integrable (fun x => f x * (S n x : ℂ)) :=
    (hW.const_mul (2^k * p f)).mono'
      (f.continuous.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Tempered.measurable_corr hs n)))
      (ae_of_all _ (hle f))
  refine ⟨hi, SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
    (fun f => ∫ x, f x * (S n x : ℂ)) ?_ ?_ ?_, fun _ => rfl⟩
  · intro f g
    simp only [add_apply, add_mul, integral_add (hi f) (hi g)]
  · intro c f
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, integral_const_mul]
  · refine ⟨s, 2^k * ∫ x, W x, mul_nonneg (by positivity)
      (integral_nonneg fun x => by unfold W; positivity), fun f => ?_⟩
    refine (norm_integral_le_of_norm_le (hW.const_mul (2^k * p f))
      (ae_of_all _ (hle f))).trans_eq ?_
    rw [integral_const_mul, mul_right_comm]

set_option linter.unusedVariables false in
/-- Temperedness under the hypotheses of the nearest-neighbor estimate.
The stronger result above uses just the product integrability supplied by `hs`. -/
theorem tempered {ν : Law} {S : Moments} {Δ : ℝ} (hd : Δ ∈ Set.Ioo (0:ℝ) 1)
    (hs : HasPointwiseCorrelations ν S) (hn : Flow.FC.NearestNeighborBound Δ S) (n : ℕ) :
    (∀ f : 𝓢(Fin n → R3, ℂ), Integrable (fun x => f x * (S n x : ℂ))) ∧
    ∃ T : 𝓢(Fin n → R3, ℂ) →L[ℂ] ℂ, ∀ f, T f = ∫ x, f x * (S n x : ℂ) :=
  tempered_of_correlations hs n

end ConformalQFT
