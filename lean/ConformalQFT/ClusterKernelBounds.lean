import ConformalQFT.OSDefinitions
import ConformalQFT.EuclideanCovariance
import ConformalQFT.KernelRP
import ConformalPhi4.Point.Integrability

/-! Integrable majorants for the two groups of a cluster integral. -/

open ConformalPhi4 MeasureTheory Filter Topology Set
namespace ConformalQFT.ClusterKernel
open Point KernelRP
noncomputable section

variable {n m : ℕ} {ν : Law} {S : Moments} {Δ : ℝ}

lemma decay (f : Kernel n) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖)^d * ‖f x‖ ≤ C := by
  let p := (Finset.Iic (d, (0 : ℕ))).sup (schwartzSeminormFamily ℂ (Fin n → R3) ℂ)
  have hp := apply_nonneg p f
  refine ⟨2^d * p f, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (d,0)) (k := d) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h
  exact h

/-- Orders below two are constant by translation invariance. -/
lemma correlation_bound (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hn : Flow.FC.NearestNeighborBound Δ S) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Conf (Fin n) R3, ‖S n x‖ ≤ C * envelope Δ x := by
  by_cases h : 2 ≤ n
  · obtain ⟨C,hC,hb⟩ := hn n h
    exact ⟨C,hC.le,fun x hx => (hb x hx).trans
      (mul_le_mul_of_nonneg_left (nearest_le_envelope h x Δ) hC.le)⟩
  refine ⟨‖S n 0‖, norm_nonneg _, fun x hx => ?_⟩
  have he : S n x = S n 0 := by
    have h0 : (0 : Fin n → R3) ∈ Conf (Fin n) R3 := by
      intro i j _
      exact Fin.ext (by omega)
    have hc : ∃ a : R3, ∀ i, x i = a := by
      by_cases hn : n = 0
      · subst n; exact ⟨0, fun i => Fin.elim0 i⟩
      let i : Fin n := ⟨0, by omega⟩
      exact ⟨x i, fun j => congrArg x (Fin.ext (by omega))⟩
    obtain ⟨a, ha⟩ := hc
    have heq : (fun i => (LinearIsometryEquiv.refl ℝ R3) ((0 : Fin n → R3) i) + a) = x :=
      funext fun i => by simp [ha]
    exact heq ▸ euclidean hi hs n (LinearIsometryEquiv.refl ℝ R3) a 0 h0
  rw [he]
  exact le_mul_of_one_le_right (norm_nonneg _) (envelope_one ..)

private lemma envelope_contract (hd : 0 < Δ) (x : Tuples n) {R : ℝ} (hr : 1 ≤ R) :
    envelope Δ x ≤ envelope Δ (R⁻¹ • x) := by
  have hr0 := zero_lt_one.trans_le hr
  refine Finset.prod_le_prod (fun i _ => zero_le_one.trans (peak_one _ _ i)) fun i _ => ?_
  refine Finset.sup'_le _ _ fun j _ => le_trans ?_ (edge_le_peak Δ (R⁻¹ • x) i j)
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  by_cases hz : x i - x j = 0
  · rw [hz, smul_zero]
  unfold edge
  refine max_le_max le_rfl (Real.rpow_le_rpow_of_nonpos ?_ ?_ (neg_nonpos.mpr hd.le))
  · exact norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hr0.ne') hz)
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)

/-- Bound each unit shell by the rescaling of a single integrable density on
the unit ball. The scaling Jacobian costs `finrank` powers of the radius. -/
theorem envelope_integrable (hd : Δ ∈ Ioo (0:ℝ) 1) (f : Kernel n) :
    Integrable (fun x => ‖f x‖ * envelope Δ x) := by
  let χ : ContDiffBump (0 : R3) := ⟨1,2,one_pos,one_lt_two⟩
  let b : Test := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  let K := weighted Δ (fun _ : Fin n => b)
  let W (x : Tuples n) := ‖f x‖ * envelope Δ x
  have hi : Integrable K := Point.weighted_integrable hd.1 (by linarith [hd.2]) _
  have hk (x : Tuples n) : 0 ≤ K x := weighted_nn ..
  have hm : AEStronglyMeasurable W volume :=
    (f.continuous.norm.measurable.mul (envelope_meas ..)).aestronglyMeasurable
  let d := Module.finrank ℝ (Tuples n)
  obtain ⟨C,hC,hf⟩ := decay f (d+2)
  let A (i : ℕ) := {x : Tuples n | (i : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ i+1}
  have hcov : ⋃ i, A i = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
  have hA (i : ℕ) : IntegrableOn W (A i) ∧
      ∫ x in A i, ‖W x‖ ≤ (C * ∫ z, K z) * (((i : ℝ)+1)^2)⁻¹ := by
    let R := (i : ℝ) + 1
    have hr : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h0 := zero_lt_one.trans_le hr
    have ha : MeasurableSet (A i) := (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
    have hdom := (hi.comp_smul (inv_ne_zero h0.ne')).const_mul (C / R^(d+2))
    have hle : ∀ᵐ x ∂volume.restrict (A i),
        ‖W x‖ ≤ (C / R^(d+2)) * K (R⁻¹ • x) := by
      filter_upwards [ae_restrict_mem ha] with x hx
      have he (j : Fin n) : b ((R⁻¹ • x) j) = 1 := by
        apply χ.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, Pi.smul_apply,
          norm_smul_of_nonneg (inv_nonneg.mpr h0.le), inv_mul_le_iff₀ h0]
        change ‖x j‖ ≤ R * 1
        rw [mul_one]
        exact (norm_le_pi_norm x j).trans hx.2
      have he' : K (R⁻¹ • x) = envelope Δ (R⁻¹ • x) := by
        simp [K, weighted, -Pi.smul_apply, he]
      have hx' : R ≤ 1 + ‖x‖ := by unfold R; rw [add_comm]; exact add_le_add_right hx.1 _
      have hnn := zero_le_one.trans (envelope_one Δ x)
      rw [he', show W x = ‖f x‖ * envelope Δ x from rfl, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul ?_ (envelope_contract hd.1 x hr) hnn (by positivity)
      rw [le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hx' _) (norm_nonneg _)).trans (hf x)
    have hiW := hdom.integrableOn.mono' hm.restrict hle
    refine ⟨hiW, (integral_mono_ae hiW.norm hdom.integrableOn hle).trans ?_⟩
    refine (setIntegral_le_integral hdom (ae_of_all _ fun x => mul_nonneg
      (by positivity) (hk _))).trans_eq ?_
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume K h0.le, smul_eq_mul]
    change C / R^(d+2) * (R^d * ∫ z, K z) = (C * ∫ z, K z) * (R^2)⁻¹
    rw [pow_add]
    field_simp
  have hsum : Summable (fun i : ℕ => (((i : ℝ) + 1)^2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  change Integrable W
  rw [← integrableOn_univ, ← hcov]
  exact integrableOn_iUnion_of_summable_integral_norm (fun i => (hA i).1)
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => (hA i).2) (hsum.mul_left _))

end
end ConformalQFT.ClusterKernel
