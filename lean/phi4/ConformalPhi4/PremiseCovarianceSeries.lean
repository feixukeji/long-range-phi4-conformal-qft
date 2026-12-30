import ConformalPhi4.PremiseCovariancePointwise

/-! Reassembling the Wick covariances from the smooth fluctuation shells. -/

open MeasureTheory Finset Filter Set Topology

namespace ConformalPhi4.Flow.FC

open Tiling

private noncomputable def covarianceTerm (D : CD) (P : CPar) {L : ℕ}
    (hL : Odd L) (h180 : 180 ≤ L) (i n : ℕ) : Sm :=
  scl (((L : ℝ) ^ (-(2 * D.Δ))) ^ n) (((L : ℝ)⁻¹) ^ n) (noiseGammaSmooth D P hL h180 (i + n))

private theorem covariance_sum_tail (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i n : ℕ) (z : E3) :
    noiseCovariance D L i z = (∑ j ∈ range n, (covarianceTerm D P hL h180 i j : E3 → ℝ) z) +
      ((L : ℝ) ^ (-(2 * D.Δ))) ^ n * noiseCovariance D L (i + n) ((((L : ℝ)⁻¹) ^ n) • z) := by
  have h₁ : 1 ≤ L := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, noiseCovariance_split D h₁ (i + n), sum_range_succ]
    simp only [covarianceTerm, scl_apply, noiseGammaSmooth, pow_succ, smul_smul]
    rw [mul_comm ((L : ℝ)⁻¹) ((L : ℝ)⁻¹ ^ n)]
    ring_nf
    simp [Nat.add_comm]

private theorem covariance_rescaled_tail (D : CD) {L : ℕ} (hL : 0 < L) (i n : ℕ) (z : E3) :
    ((L : ℝ) ^ (-(2 * D.Δ))) ^ n * noiseCovariance D L (i + n) ((((L : ℝ)⁻¹) ^ n) • z) =
      ((L : ℝ) ^ i) ^ (2 * D.Δ) *
        ∫ q in Ioi (covarianceLower L (i + n)) ×ˢ (Set.univ : Set E3),
          D.kS [] ((L : ℝ) ^ i • z) q * D.kS [] 0 q := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have hsmul : (L : ℝ) ^ (i + n) • (((L : ℝ)⁻¹) ^ n • z) = (L : ℝ) ^ i • z := by
    rw [smul_smul, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
  have hrpow : ((L : ℝ) ^ (-(2 * D.Δ))) ^ n * ((L : ℝ) ^ (i + n)) ^ (2 * D.Δ) =
      ((L : ℝ) ^ i) ^ (2 * D.Δ) := by
    have he : ((L : ℝ) ^ (-(2 * D.Δ))) ^ n * ((L : ℝ) ^ n) ^ (2 * D.Δ) = 1 := by
      rw [← Real.rpow_mul_natCast hp.le (-(2 * D.Δ)) n, ← Real.rpow_natCast_mul hp.le n (2 * D.Δ),
        ← Real.rpow_add hp, show -(2 * D.Δ) * n + n * (2 * D.Δ) = 0 by ring, Real.rpow_zero]
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity), mul_left_comm, he, mul_one]
  simp only [noiseCovariance, hsmul, ← mul_assoc, hrpow]

private theorem covariance_tail_tendsto (D : CD) {L : ℕ} (hL : 1 < L) (i : ℕ) (z : E3) :
    Tendsto (fun n : ℕ => ((L : ℝ) ^ (-(2 * D.Δ))) ^ n *
      noiseCovariance D L (i + n) ((((L : ℝ)⁻¹) ^ n) • z)) atTop (𝓝 0) := by
  let f (q : ℝ × E3) := D.kS [] ((L : ℝ) ^ i • z) q * D.kS [] 0 q
  let U (n : ℕ) := Ioi (covarianceLower L (i + n)) ×ˢ (Set.univ : Set E3)
  have hU (n : ℕ) : MeasurableSet (U n) := measurableSet_Ioi.prod MeasurableSet.univ
  have hfm : Measurable f := (D.kS_meas [] _).mul (D.kS_meas [] _)
  have hf : Integrable f := (D.kS_mem [] _).integrable_mul (D.kS_mem [] _)
  have hpow : Tendsto (fun n : ℕ => (L : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)
  have hlim : ∀ᵐ q ∂volume, Tendsto (fun n => (U n).indicator f q) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun q => tendsto_const_nhds.congr' ?_
    filter_upwards [hpow.eventually_ge_atTop q.1, eventually_ge_atTop 1] with n hn hn'
    apply (indicator_of_notMem ?_ _).symm
    intro hq
    have hlt := hq.1
    rw [covarianceLower, if_neg (by omega : i + n ≠ 0), pow_add] at hlt
    have hh : (L : ℝ) ^ n ≤ (L : ℝ) ^ i * (L : ℝ) ^ n :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hL.le))
    exact (not_lt_of_ge (hn.trans hh)) hlt
  have hD := tendsto_integral_of_dominated_convergence (fun q => ‖f q‖)
    (fun n => (hfm.indicator (hU n)).aestronglyMeasurable) hf.norm
    (fun n => Filter.Eventually.of_forall fun q => by simp [Set.indicator_apply]; split_ifs <;> simp) hlim
  simp_rw [integral_indicator (hU _)] at hD
  simp_rw [covariance_rescaled_tail D (by omega : 0 < L) i _ z]
  simpa only [integral_zero, mul_zero] using hD.const_mul (((L : ℝ) ^ i) ^ (2 * D.Δ))

/-- A smooth representative of the actual Wick covariance, with uniform derivative bounds. -/
theorem noiseCovariance_smooth (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) (i : ℕ) :
    ∃ C : Sm, (C : E3 → ℝ) = noiseCovariance D L i ∧
      ∀ (l : List (Fin 3)) (z : E3), |(pw l C : E3 → ℝ) z| ≤ 4 * (D.cS [] * D.cS l) := by
  let lam := (L : ℝ) ^ (-(2 * D.Δ))
  let s := (L : ℝ)⁻¹
  let f := covarianceTerm D P hL h180 i
  let v (l : List (Fin 3)) (j : ℕ) := 2 * (D.cS [] * D.cS l) * lam ^ j
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hp : (0 : ℝ) < L := by linarith
  have hs : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlam0 : 0 ≤ lam := Real.rpow_nonneg hp.le _
  have hlam₂ : lam ≤ 1 / 2 := by
    calc
      _ ≤ (L : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hLr
  have hlam1 : lam < 1 := hlam₂.trans_lt (by norm_num)
  have hvs (l : List (Fin 3)) : Summable (v l) := (summable_geometric_of_lt_one hlam0 hlam1).mul_left _
  have hfv (l : List (Fin 3)) (j : ℕ) (x : E3) : |(pw l (f j) : E3 → ℝ) x| ≤ v l j := by
    unfold f covarianceTerm
    rw [pw_scl, scl_apply, abs_mul, abs_of_nonneg (by positivity)]
    change _ * |(pw l (noiseGammaSmooth D P hL h180 (i + j)) : E3 → ℝ) ((s ^ j) • x)| ≤ _
    calc
      _ ≤ (lam ^ j * (s ^ j) ^ l.length) * (2 * (D.cS [] * D.cS l)) := by
        gcongr
        exact noiseGamma_pw_sup D P hL h180 hΔ₁ hΔ₂ _ l _
      _ ≤ _ := by
        rw [show v l j = lam ^ j * (2 * (D.cS [] * D.cS l)) by unfold v; ring]
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (D.cS_nonneg []) (D.cS_nonneg l)))
        exact mul_le_of_le_one_right (pow_nonneg hlam0 _)
          (pow_le_one₀ (pow_nonneg (inv_nonneg.mpr hp.le) _) (pow_le_one₀ (inv_nonneg.mpr hp.le) hs))
  obtain ⟨C, hC⟩ := sum_sm hvs hfv
  refine ⟨C, ?_, ?_⟩
  · funext z
    have hsum := (hC [] z).tendsto_sum_nat
    have htail := covariance_tail_tendsto D (by omega : 1 < L) i z
    have h := hsum.add htail
    simp only [pw_nil, add_zero] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
    exact covariance_sum_tail D P hL h180 i n z
  · intro l z
    rw [← (hC l z).tsum_eq, ← Real.norm_eq_abs]
    have hb : Summable (fun j => ‖(pw l (f j) : E3 → ℝ) z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by simpa only [Real.norm_eq_abs] using hfv l j z) (hvs l)
    refine (norm_tsum_le_tsum_norm hb).trans ?_
    refine (hb.tsum_le_tsum (fun j => by simpa only [Real.norm_eq_abs] using hfv l j z) (hvs l)).trans ?_
    rw [show (∑' j, v l j) = (2 * (D.cS [] * D.cS l)) * ∑' j : ℕ, lam ^ j by simp only [v, tsum_mul_left],
      tsum_geometric_of_lt_one hlam0 hlam1]
    have hInv : (1 - lam)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hlam1)]
      linarith
    have hb0 := mul_nonneg (D.cS_nonneg []) (D.cS_nonneg l)
    nlinarith [mul_le_mul_of_nonneg_left hInv hb0]

end ConformalPhi4.Flow.FC
