import ConformalQFT.Definitions
import ConformalQFT.GrowthComplete
import ConformalPhi4.Point.Distance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Polynomial growth of the total variation of a correlation density.
We use absolute integrability against products, including products of one and
the same nonnegative test. This argument also works in orders zero and one. -/

open ConformalPhi4 MeasureTheory Filter Set Topology
open scoped SchwartzMap Uniformity ENNReal

namespace ConformalQFT.Tempered
open SchwartzSep
noncomputable section

variable {ν : Law} {S : Moments}

private lemma eval_cont (x : R3) : Continuous (fun f : Test => f x) :=
  (SchwartzMap.toBoundedContinuousFunctionCLM ℝ R3 ℝ).continuous.eval_const x

private def cone : Set Test := {f | ∀ x : R3, 0 ≤ f x}

private lemma cone_baire : BaireSpace cone := by
  have hc : IsClosed cone := by
    simp only [cone, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (eval_cont x)
  have : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : CompleteSpace Test := Growth.schwartz_complete
  have := hc.isCompletelyPseudoMetrizableSpace
  infer_instance

private def density (S : Moments) (n : ℕ) (f : Test) (x : Fin n → R3) :=
  (∏ i, f (x i)) * S n x

private lemma density_int (hs : HasPointwiseCorrelations ν S) (n : ℕ) (f : Test) :
    Integrable (density S n f) :=
  hs.integrable n (fun _ => f)

private lemma closed_mass (hs : HasPointwiseCorrelations ν S) (n j : ℕ) :
    IsClosed {f : Test | ∫ x, ‖density S n f x‖ ≤ j} := by
  refine IsSeqClosed.isClosed fun u f hu huf => ?_
  change ∫ x, ‖density S n f x‖ ≤ j
  rw [← ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg j),
    ofReal_integral_norm_eq_lintegral_enorm (density_int hs n f)]
  have hlim (x : Fin n → R3) :
      liminf (fun k => ‖density S n (u k) x‖ₑ) atTop = ‖density S n f x‖ₑ := by
    have hc : Continuous (fun g => density S n g x) :=
      (continuous_finsetProd _ fun i _ => eval_cont (x i)).mul continuous_const
    exact ((hc.tendsto f).comp huf).enorm.liminf_eq
  have hm (k : ℕ) : AEMeasurable (fun x => ‖density S n (u k) x‖ₑ) volume :=
    (density_int hs n (u k)).aemeasurable.enorm
  simp_rw [← hlim]
  refine (lintegral_liminf_le' hm).trans (liminf_le_of_frequently_le' (.of_forall fun k => ?_))
  rw [← ofReal_integral_norm_eq_lintegral_enorm (density_int hs n _)]
  exact ENNReal.ofReal_le_ofReal (hu k)

/-- Baire on the closed cone avoids cancellation: adding the center of the
neighborhood only increases the product of nonnegative values. -/
private lemma uniform_mass (hs : HasPointwiseCorrelations ν S) (n : ℕ) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Test, (∀ x, 0 ≤ f x) →
      P R3 m f ≤ a → ∫ x, ‖density S n f x‖ ≤ C := by
  have : BaireSpace cone := cone_baire
  have : Nonempty cone := ⟨⟨0, fun _ => le_rfl⟩⟩
  let A (j : ℕ) := {f : cone | ∫ x, ‖density S n f.val x‖ ≤ j}
  have hc (j : ℕ) : IsClosed (A j) := (closed_mass hs n j).preimage continuous_subtype_val
  have hA : ⋃ j, A j = univ := eq_univ_of_forall fun f =>
    mem_iUnion.mpr (exists_nat_ge (∫ x, ‖density S n f.val x‖))
  obtain ⟨j, g, hg⟩ := nonempty_interior_of_iUnion_of_closed hc hA
  obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype cone g (A j)).mp (mem_interior_iff_mem_nhds.mp hg)
  obtain ⟨s, b, hb, hsU⟩ := ((schwartz_withSeminorms ℝ R3 ℝ).mem_nhds_iff _ _).mp hU
  let m := s.sup (fun q => max q.1 q.2)
  have hP : s.sup (schwartzSeminormFamily ℝ R3 ℝ) ≤ P R3 m := by
    refine Finset.sup_mono fun q hq => ?_
    have : max q.1 q.2 ≤ m := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  refine ⟨m, b/2, half_pos hb, j, Nat.cast_nonneg _, fun f hf hpf => ?_⟩
  let u : cone := ⟨g.val + f, fun x => add_nonneg (g.property x) (hf x)⟩
  have hu : u ∈ A j := by
    apply hsub
    change g.val + f ∈ U
    apply hsU
    rw [Seminorm.mem_ball, add_sub_cancel_left]
    exact (hP f).trans_lt (hpf.trans_lt (half_lt_self hb))
  refine le_trans (integral_mono (density_int hs n f).norm (density_int hs n u.val).norm ?_) hu
  intro x
  change ‖density S n f x‖ ≤ ‖density S n u.val x‖
  unfold density
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => hf _),
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => u.property _)]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun _ _ => hf _) (fun i _ => le_add_of_nonneg_left (g.property (x i))))
    (norm_nonneg _)

private def bump : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

private def cutoff : Test := bump.hasCompactSupport.toSchwartzMap bump.contDiff

private def dilate (R : ℝ) (hR : 1 ≤ R) : Test :=
  have hr : 0 < R := zero_lt_one.trans_le hR
  have h : HasCompactSupport cutoff := bump.hasCompactSupport
  (h.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hr.ne'))).toSchwartzMap
    ((cutoff.smooth ⊤).comp (contDiff_id.const_smul R⁻¹))

private lemma dilate_le (R : ℝ) (hR : 1 ≤ R) (m : ℕ) :
    P R3 m (dilate R hR) ≤ R^m * P R3 m cutoff := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine P_le (mul_nonneg (by positivity) (apply_nonneg _ _)) fun k hk l hl x => ?_
  change ‖x‖^k * ‖iteratedFDeriv ℝ l (fun z => cutoff (R⁻¹ • z)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ (cutoff.smooth l), norm_smul, norm_pow, norm_inv,
    Real.norm_of_nonneg hr.le]
  have he : ‖x‖^k = R^k * ‖R⁻¹ • x‖^k := by
    rw [← mul_pow, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  rw [he, mul_assoc]
  apply mul_le_mul (pow_le_pow_right₀ hR hk) _ (by positivity) (by positivity)
  refine le_trans ?_ (le_P hk hl cutoff (R⁻¹ • x))
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)))
    (by positivity)

lemma measurable_corr (hs : HasPointwiseCorrelations ν S) (n : ℕ) :
    AEStronglyMeasurable (S n) volume := by
  have h := (hs.cont n).aestronglyMeasurable (μ := volume) isOpen_conf.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (Point.ae_conf n)] at h

/-- The `L¹` mass in a ball is bounded by a polynomial in its radius. -/
theorem ball_bound (hs : HasPointwiseCorrelations ν S) (n : ℕ) :
    ∃ d : ℕ, ∃ C ≥ (0 : ℝ), ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (S n) {x | ‖x‖ ≤ R} ∧
      ∫ x in {x | ‖x‖ ≤ R}, ‖S n x‖ ≤ C * R^d := by
  obtain ⟨m, a, ha, J, hJ, h⟩ := uniform_mass hs n
  let B := (P R3 m cutoff + 1) / a
  have hp := apply_nonneg (P R3 m) cutoff
  have hb : 0 < B := by unfold B; positivity
  refine ⟨m*n, B^n * J, by positivity, fun R hR => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  let D := B * R^m
  have hd : 0 < D := by unfold D; positivity
  let f := D⁻¹ • dilate R hR
  have hf (x : R3) : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr hd.le) (bump.nonneg' (R⁻¹ • x))
  have hpf : P R3 m f ≤ a := by
    rw [show f = D⁻¹ • dilate R hR from rfl, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hd]
    refine (dilate_le R hR m).trans ?_
    unfold D B
    rw [mul_right_comm, div_mul_cancel₀ _ ha.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr.le m)
  have hf1 (y : R3) (hy : ‖y‖ ≤ R) : f y = D⁻¹ := by
    change D⁻¹ * bump (R⁻¹ • y) = _
    rw [bump.one_of_mem_closedBall, mul_one]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr]
    simpa [bump] using hy
  let A : Set (Fin n → R3) := {x | ‖x‖ ≤ R}
  have hdom := (density_int hs n f).norm.const_mul (D ^ n)
  have he : (fun x => ‖S n x‖) =ᵐ[volume.restrict A] fun x => D^n * ‖density S n f x‖ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_le measurable_norm
      measurable_const)] with x hx
    have e (i : Fin n) : f (x i) = D⁻¹ := hf1 _ ((norm_le_pi_norm x i).trans hx)
    simp only [density, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_mul,
      norm_pow, norm_inv, Real.norm_of_nonneg hd.le, inv_pow]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hd.ne'), one_mul]
  refine ⟨(integrable_norm_iff (measurable_corr hs n).restrict).mp
    (hdom.integrableOn.congr he.symm), ?_⟩
  rw [integral_congr_ae he]
  refine (setIntegral_le_integral hdom (ae_of_all _ fun _ => mul_nonneg
    (pow_nonneg hd.le _) (norm_nonneg _))).trans ?_
  simp only [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h f hf hpf) (pow_nonneg hd.le n)).trans_eq ?_
  unfold D
  rw [mul_pow, pow_mul]
  ring

end
end ConformalQFT.Tempered
