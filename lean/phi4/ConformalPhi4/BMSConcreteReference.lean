import ConformalPhi4.PremiseCovarianceData
import ConformalPhi4.BMSConcreteCritical
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The C6 reference coefficient for the normalized noise used by the concrete flow. -/

open MeasureTheory Set
open scoped ContDiff

namespace ConformalPhi4.Flow.FC

private theorem vanishes_on_closed_boundary {f : E3 → ℝ} (hf : Continuous f)
    {r : ℝ} (h : ∀ x, r < ‖x‖ → f x = 0) : ∀ x, r ≤ ‖x‖ → f x = 0 := by
  have hs : Function.support f ⊆ Metric.closedBall (0 : E3) r := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun he => hx (h x he)
  have ho : IsOpen (Function.support f) := isOpen_ne_fun hf continuous_const
  have hi := ho.subset_interior_iff.mpr hs
  rw [interior_closedBall'] at hi
  intro x hx
  by_contra hn
  exact (not_lt_of_ge hx) (by simpa [Metric.mem_ball, dist_zero_right] using hi hn)

private theorem cv_reference (G : Sm) (hG : Cs G) (hs : ∀ x, (1 / 4 : ℝ) < ‖x‖ → (G : E3 → ℝ) x = 0)
    (he : ∀ x, (G : E3 → ℝ) (-x) = (G : E3 → ℝ) x)
    (hn : ∀ x, 0 ≤ (G : E3 → ℝ) x) (hG1 : 0 < ∫ x, (G : E3 → ℝ) x) :
    ∃ K ≥ 0, Cov141.UOk (Cov141.cv volume (G : E3 → ℝ)) K ∧
      (∀ x, 0 ≤ Cov141.cv volume (G : E3 → ℝ) x) ∧ 0 < Cov141.cv volume (G : E3 → ℝ) 0 := by
  let u := Cov141.cv volume (G : E3 → ℝ)
  have hsmooth : ContDiff ℝ ∞ u := hG.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (sm G) (sm_cont G).locallyIntegrable
  have heu (x : E3) : u (-x) = u x := by
    unfold u Cov141.cv
    rw [← integral_neg_eq_self (fun y : E3 => (G : E3 → ℝ) y * (G : E3 → ℝ) (-x - y)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change (G : E3 → ℝ) (-y) * (G : E3 → ℝ) (-x - -y) = _
    rw [he, show -x - -y = -(x - y) by abel, he]
  have hsu (x : E3) (hx : (1 / 2 : ℝ) < ‖x‖) : u x = 0 := by
    rw [show u = Cov141.sm volume G 1 G from Cov141.cv_eq_sm]
    exact Cov141.sm_supp hs hs 1 (by norm_num; linarith)
  have huc : HasCompactSupport u := HasCompactSupport.intro (isCompact_closedBall (0 : E3) (1 / 2))
    fun x hx => hsu x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  have hnu (x : E3) : 0 ≤ u x := integral_nonneg fun y => mul_nonneg (hn y) (hn (x - y))
  have h0 : 0 < u 0 := by
    have hne : ∃ x, (G : E3 → ℝ) x ≠ 0 := by
      by_contra! hzero
      simp [hzero] at hG1
    obtain ⟨x, hx⟩ := hne
    simp only [u, Cov141.cv, zero_sub, he]
    exact integral_pos_of_integrable_nonneg_nonzero ((sm_cont G).mul (sm_cont G))
      (((sm_cont G).mul (sm_cont G)).integrable_of_hasCompactSupport hG.mul_right)
      (fun y => mul_nonneg (hn y) (hn y)) (mul_ne_zero hx hx)
  have hC4 : ContDiff ℝ 4 u :=
    hsmooth.of_le (WithTop.coe_le_coe.mpr (show (4 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨K, hK, hU⟩ := Cov141.uOk_of_smooth hC4 huc heu
    (vanishes_on_closed_boundary hsmooth.continuous hsu)
  exact ⟨K, hK, hU, hnu, h0⟩

private theorem referenceA_cv_smul (G : Sm) (t p L : ℝ) :
    Cov141.referenceA volume p (Cov141.cv volume ((t • G : Sm) : E3 → ℝ)) L =
      t ^ 4 * Cov141.referenceA volume p (Cov141.cv volume (G : E3 → ℝ)) L := by
  let u := Cov141.cv volume (G : E3 → ℝ)
  let v := Cov141.cv volume ((t • G : Sm) : E3 → ℝ)
  have hcv (x : E3) : v x = t ^ 2 * u x := by
    unfold v u Cov141.cv
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    change (t * (G : E3 → ℝ) y) * (t * (G : E3 → ℝ) (x - y)) = _
    ring
  have hPU (x : E3) : Cov141.PU p v 0 1 x = t ^ 2 * Cov141.PU p u 0 1 x := by
    rw [Cov141.PU, Cov141.PU, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun τ _ => by rw [hcv]; ring)
  change Cov141.referenceA volume p v L = t ^ 4 * Cov141.referenceA volume p u L
  unfold Cov141.referenceA
  simp_rw [hPU]
  have he (x : E3) :
      (L ^ p * (t ^ 2 * Cov141.PU p u 0 1 (L • x))) ^ 2 - (t ^ 2 * Cov141.PU p u 0 1 x) ^ 2 =
        t ^ 4 * ((L ^ p * Cov141.PU p u 0 1 (L • x)) ^ 2 - (Cov141.PU p u 0 1 x) ^ 2) := by ring
  simp_rw [he, integral_const_mul]
  ring

/-- C6 for a fixed reference bump with its amplitude in a compact positive interval. -/
theorem exists_cv_referenceA_uniform (G : Sm) (hG : Cs G)
    (hs : ∀ x, (1 / 4 : ℝ) < ‖x‖ → (G : E3 → ℝ) x = 0)
    (he : ∀ x, (G : E3 → ℝ) (-x) = (G : E3 → ℝ) x)
    (hn : ∀ x, 0 ≤ (G : E3 → ℝ) x) (hG1 : 0 < ∫ x, (G : E3 → ℝ) x)
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ B > 0, ∀ t ∈ Icc lo hi, ∀ (L ε : ℝ), 1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
      Real.log L / B ≤ Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume ((t • G : Sm) : E3 → ℝ)) L ∧
      Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume ((t • G : Sm) : E3 → ℝ)) L ≤ B * Real.log L := by
  obtain ⟨K, hK, hU, hU0, hU1⟩ := cv_reference G hG hs he hn hG1
  obtain ⟨B, hB, hbound⟩ := Cov141.referenceA_log_bounds volume (by simp : Module.finrank ℝ E3 = 3) hU hU0 hU1
  let A := max (B / lo ^ 4) (hi ^ 4 * B)
  have hBA : 0 < B / lo ^ 4 := by positivity
  refine ⟨A, hBA.trans_le (le_max_left _ _), fun t ht L ε hL hε hε' hsmall => ?_⟩
  rw [referenceA_cv_smul]
  obtain ⟨hmin, hmax⟩ := hbound L ε hL hε hε' hsmall
  have hlog := Real.log_nonneg hL
  have ht0 : 0 ≤ t := hlo.le.trans ht.1
  have h₁ : lo ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hlo.le ht.1 _
  have h₂ : t ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ ht0 ht.2 _
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ Real.log L / (B / lo ^ 4) := div_le_div_of_nonneg_left hlog hBA (le_max_left _ _)
      _ = lo ^ 4 * (Real.log L / B) := by rw [div_div_eq_mul_div, mul_comm (Real.log L), mul_div_assoc]
      _ ≤ _ := mul_le_mul h₁ hmin (div_nonneg hlog hB.le) (by positivity)
  · calc
      _ ≤ hi ^ 4 * (B * Real.log L) := mul_le_mul h₂ hmax ((div_nonneg hlog hB.le).trans hmin) (by positivity)
      _ = (hi ^ 4 * B) * Real.log L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog


/-- The concrete normalization allows the C6 and C1–C5 constants to be chosen together. -/
theorem exists_normalized_reference_with_shape (ρ : Mollifier R3) (σ : ℕ) :
    ∃ ℓ > 0, ∃ K₁ > 0, ∃ Kᵣ > 0, ∃ (r G : Sm) (lo hi K : ℝ), Cs r ∧ Cs G ∧
      0 < lo ∧ lo ≤ hi ∧ 0 < (∫ x, (G : E3 → ℝ) x) ∧
      Cov141.UOk (Cov141.cv volume (G : E3 → ℝ)) K ∧ ∀ ε ∈ Ioc (0 : ℝ) (1 / 5),
      ∃ D : CD, D.Δ = BMS.scalingDimension ε ∧ D.ρ = r ∧
        (∃ t ∈ Icc lo hi, D.g = t • G) ∧ RhoOf D ρ ℓ ∧ D.Nrm ∧ Rad (D.g : E3 → ℝ) ∧
        (CD.n1 D.ρ = ∫ y : R3, |ρ.toFun y|) ∧
        (∀ L : ℝ, 1 ≤ L → ε * Real.log L ≤ 1 →
          Real.log L / Kᵣ ≤ Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume (D.g : E3 → ℝ)) L ∧
          Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume (D.g : E3 → ℝ)) L ≤ Kᵣ * Real.log L) ∧
        ∀ (P : CPar) (L : ℕ) (hL : Odd L), 180 ≤ L → ∀ i : ℕ,
          ∃ data : BMS.CovarianceData K₁ σ L ε,
            (data.Γ : E3 → ℝ) = noiseGamma D L i ∧
            (data.C : E3 → ℝ) = noiseCovariance D L i ∧
            (data.Cp : E3 → ℝ) = noiseCovariance D L (i + 1) ∧ Nonempty (BMS.FluctuationLaw data) := by
  obtain ⟨ℓ, hℓ, ρ₀, G, lo, hi, hρ₀, hG, hlo, hfamily⟩ := exists_normalized_cd_uniform ρ
  have hzero : (3 / 4 : ℝ) ∈ Icc (7 / 10 : ℝ) (3 / 4) := by constructor <;> norm_num
  obtain ⟨D₀, t₀, _, _, _, _, _, hlow, hhigh, hD₀, _⟩ := hfamily (3 / 4) hzero
  have ht₀ : 0 < t₀ := hlo.trans_le hlow
  have hhi := ht₀.trans_le hhigh
  have hGval (x : E3) : (D₀.g : E3 → ℝ) x = t₀ * (G : E3 → ℝ) x := by rw [hD₀]; rfl
  have hs (x : E3) (hx : (1 / 4 : ℝ) < ‖x‖) : (G : E3 → ℝ) x = 0 := by
    have h := D₀.gs x hx
    rw [hGval] at h
    exact (mul_eq_zero.mp h).resolve_left ht₀.ne'
  have he (x : E3) : (G : E3 → ℝ) (-x) = (G : E3 → ℝ) x := by
    have h := D₀.ge x
    rw [hGval, hGval] at h
    exact mul_left_cancel₀ ht₀.ne' h
  have hn (x : E3) : 0 ≤ (G : E3 → ℝ) x := by
    have h := D₀.g0 x
    rw [hGval] at h
    exact nonneg_of_mul_nonneg_right h ht₀
  have hG1 : 0 < ∫ x, (G : E3 → ℝ) x := by
    have h := D₀.g1
    simp_rw [hGval, integral_const_mul] at h
    exact pos_of_mul_pos_right h ht₀.le
  obtain ⟨Kᵣ, hKᵣ, hKref⟩ := exists_cv_referenceA_uniform G hG hs he hn hG1 (hi := hi) hlo
  obtain ⟨K₁, hK₁, hcov⟩ := exists_covarianceData_uniform σ ρ₀ G hρ₀ hG hi hhi.le
  obtain ⟨K, _, hU, _, _⟩ := cv_reference G hG hs he hn hG1
  refine ⟨ℓ, hℓ, K₁, hK₁, Kᵣ, hKᵣ, ρ₀, G, lo, hi, K, hρ₀, hG, hlo,
    hlow.trans hhigh, hG1, hU, fun ε hε => ?_⟩
  have hΔ : BMS.scalingDimension ε ∈ Icc (7 / 10 : ℝ) (3 / 4) := by
    unfold BMS.scalingDimension
    exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨D, t, hd, hρ, hNrm, hR, hm, hlow', hhigh', hg, hρeq⟩ := hfamily (BMS.scalingDimension ε) hΔ
  refine ⟨D, hd, hρeq, ⟨t, ⟨hlow', hhigh'⟩, hg⟩, hρ, hNrm, hR, hm, ?_, fun P L hL h180 => ?_⟩
  · intro L hL hsmall
    rw [hg]
    exact hKref t ⟨hlow', hhigh'⟩ L ε hL hε.1.le (hε.2.trans (by norm_num)) hsmall
  · exact hcov D P ρ ℓ t ε L hL h180 hρ hR hρeq hg (hlo.le.trans hlow') hhigh'
      (hd.symm ▸ hΔ.1) hd (hd.symm ▸ hΔ.2)

/-- The concrete normalization allows the C6 and C1–C5 constants to be chosen together. -/
theorem exists_normalized_reference_covariance_family (ρ : Mollifier R3) (σ : ℕ) :
    ∃ ℓ > 0, ∃ K₁ > 0, ∃ Kᵣ > 0, ∀ ε ∈ Ioc (0 : ℝ) (1 / 5),
      ∃ D : CD, D.Δ = BMS.scalingDimension ε ∧ RhoOf D ρ ℓ ∧ D.Nrm ∧ Rad (D.g : E3 → ℝ) ∧
        (CD.n1 D.ρ = ∫ y : R3, |ρ.toFun y|) ∧
        (∀ L : ℝ, 1 ≤ L → ε * Real.log L ≤ 1 →
          Real.log L / Kᵣ ≤ Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume (D.g : E3 → ℝ)) L ∧
          Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume (D.g : E3 → ℝ)) L ≤ Kᵣ * Real.log L) ∧
        ∀ (P : CPar) (L : ℕ) (hL : Odd L), 180 ≤ L → ∀ i : ℕ,
          ∃ data : BMS.CovarianceData K₁ σ L ε,
            (data.Γ : E3 → ℝ) = noiseGamma D L i ∧
            (data.C : E3 → ℝ) = noiseCovariance D L i ∧
            (data.Cp : E3 → ℝ) = noiseCovariance D L (i + 1) ∧ Nonempty (BMS.FluctuationLaw data) := by
  obtain ⟨ℓ, hℓ, K₁, hK₁, Kᵣ, hKᵣ, _, _, _, _, _, _, _, _, _, _, _, H⟩ :=
    exists_normalized_reference_with_shape ρ σ
  refine ⟨ℓ, hℓ, K₁, hK₁, Kᵣ, hKᵣ, fun ε hε => ?_⟩
  obtain ⟨D, hd, _, _, h⟩ := H ε hε
  exact ⟨D, hd, h⟩

/-- The quartic coefficient of a smoothed positive shell differs from the reference
coefficient by a uniform multiple of the square of the smearing length. -/
theorem referenceA_gap {p K W L s : ℝ} {u w : E3 → ℝ}
    (hu : Cov141.UOk u K) (hw : Cov141.WOk volume w W) (hp : 1 ≤ p)
    (hL : 1 ≤ L) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |(36 * ∫ x : E3, (L ^ p * Cov141.Ck volume p u w s (L • x)) ^ 2 -
        (Cov141.Ck volume p u w (s / L) x) ^ 2) - Cov141.referenceA volume p u L| ≤
      (288 * ((L ^ p) ^ 2 + 1) * (K * W * (W * K + K))) * s ^ 2 := by
  let f := Cov141.PU p u 0 1
  let g := Cov141.Ck volume p u w s
  let g' := Cov141.Ck volume p u w (s / L)
  let v (x : E3) := (L ^ p * g (L • x)) ^ 2 - (g' x) ^ 2
  let v₀ (x : E3) := (L ^ p * f (L • x)) ^ 2 - (f x) ^ 2
  let b := K * W * (W * K + K)
  have hK := hu.K0
  have hW := hw.W0
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hL0 := zero_lt_one.trans_le hL
  have hs₀ : 0 ≤ s / L := div_nonneg hs hL0.le
  have hs₁ : s / L ≤ s := div_le_self hs hL
  have hf : Continuous f := Cov141.PU_cont hp hu.cont 0 1
  have hv : Continuous v := by
    unfold v g g'
    apply Continuous.sub
    · exact (continuous_const.mul ((Cov141.sm_cont hw hf s).comp (continuous_const_smul _))).pow 2
    · exact (Cov141.sm_cont hw hf (s / L)).pow 2
  have hv₀ : Continuous v₀ := by unfold v₀; fun_prop
  have hzs (x : E3) (hx : 1 ≤ ‖x‖) : v x = 0 := by
    simp only [v, g, g', Cov141.Ck_range hu hw hp hL hs hs' hx, sub_self]
  have hz₀ (x : E3) (hx : 1 ≤ ‖x‖) : v₀ x = 0 := by
    simp only [v₀, f, Cov141.C_range hu hp hL hx, sub_self]
  have hi : Integrable v := Cov141.cs_int hv (fun x hx => hzs x hx.le)
  have hi₀ : Integrable v₀ := Cov141.cs_int hv₀ (fun x hx => hz₀ x hx.le)
  have hsq (t : ℝ) (x : E3) : |(Cov141.Ck volume p u w t x) ^ 2 - (f x) ^ 2| ≤ b * t ^ 2 := by
    let e := Cov141.Ck volume p u w t x
    change |e ^ 2 - f x ^ 2| ≤ _
    rw [show e ^ 2 - f x ^ 2 = (e - f x) * (e + f x) by ring, abs_mul]
    have hsum := (abs_add_le e (f x)).trans (add_le_add (Cov141.lemma_14_1_c0 hu hw hp t x)
      (Cov141.C_bd hu hp x))
    exact (mul_le_mul (Cov141.lemma_14_1_d0 hu hw hp t x) hsum (abs_nonneg _) (by positivity)).trans_eq (by simp [b]; ring)
  have hpt (x : E3) : ‖v x - v₀ x‖ ≤ ((L ^ p) ^ 2 + 1) * b * s ^ 2 := by
    rw [Real.norm_eq_abs]
    have hsq' := (hsq (s / L) x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀ hs₁ 2) hb)
    have hsc : |(L ^ p * g (L • x)) ^ 2 - (L ^ p * f (L • x)) ^ 2| ≤ (L ^ p) ^ 2 * (b * s ^ 2) := by
      rw [mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hsq s (L • x)) (sq_nonneg _)
    rw [show v x - v₀ x = ((L ^ p * g (L • x)) ^ 2 - (L ^ p * f (L • x)) ^ 2) -
      ((g' x) ^ 2 - (f x) ^ 2) by dsimp [v, v₀]; ring]
    exact ((abs_sub _ _).trans (add_le_add hsc hsq')).trans_eq (by ring)
  change |36 * (∫ x, v x) - 36 * (∫ x, v₀ x)| ≤ _
  rw [← mul_sub, ← integral_sub hi hi₀, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : E3) 1) (fun x hx => ?_)]
  · have hvol : volume (Metric.closedBall (0 : E3) 1) = ENNReal.ofReal 8 := by
      rw [Real.volume_pi_closedBall _ zero_le_one]; norm_num
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall (0 : E3) 1)
      (f := fun x => v x - v₀ x) (by rw [hvol]; exact ENNReal.ofReal_lt_top) (fun x _ => hpt x)
    rw [Real.norm_eq_abs, Measure.real, hvol, ENNReal.toReal_ofReal (by norm_num)] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by dsimp [b]; ring)
  · have hx' : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [hzs x hx'.le, hz₀ x hx'.le, sub_zero]


/-- The quartic coefficient of the actual positive layer has the B12 nonautonomous decay. -/
theorem noiseCovariance_referenceA_gap (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) {K W : ℝ}
    (hu : Cov141.UOk (Cov141.cv volume (D.g : E3 → ℝ)) K)
    (hw : Cov141.WOk volume (Cov141.cv volume (D.ρ : E3 → ℝ)) W)
    {i : ℕ} (hi : i ≠ 0) :
    let p := 2 * D.Δ
    let C : Flow.Cov := ⟨noiseCovariance D L i, noiseCovariance D L (i + 1)⟩
    |(36 * ∫ x : E3, BMS.covariancePower L D.Δ C 2 x) -
      Cov141.referenceA volume p (Cov141.cv volume (D.g : E3 → ℝ)) L| ≤
      (288 * (((L : ℝ) ^ p) ^ 2 + 1) * (K * W * (W * K + K))) * ((L : ℝ) ^ (2 * i))⁻¹ := by
  let s := ((L : ℝ) ^ i)⁻¹
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (0 : ℝ) < L := zero_lt_one.trans_le hLr
  have hs : 0 ≤ s := inv_nonneg.2 (pow_nonneg hLp.le _)
  have hs' : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLr)
  have hscale : ((L : ℝ) ^ (i + 1))⁻¹ = s / L := by rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hpow : s ^ 2 = ((L : ℝ) ^ (2 * i))⁻¹ := by rw [inv_pow, ← pow_mul, Nat.mul_comm]
  have hp : 1 ≤ 2 * D.Δ := by linarith
  have h := referenceA_gap hu hw hp hLr hs hs'
  rw [hpow] at h
  simpa only [BMS.covariancePower, noiseCovariance_pos_eq_Ck D P hL h180 hΔ₁ hΔ₂ hu hw hi,
    noiseCovariance_pos_eq_Ck D P hL h180 hΔ₁ hΔ₂ hu hw (Nat.succ_ne_zero i), hscale] using h

/-- The initial B12 coefficient and the positive-shell comparison give one drift
constant for the entire sequence of covariance pairs. -/
theorem noiseCovariance_referenceA_gap_all (D : CD) (P : CPar) {L : ℕ}
    (hL : Odd L) (h180 : 180 ≤ L) (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4)
    {K W K₀ Kᵣ : ℝ} (hu : Cov141.UOk (Cov141.cv volume (D.g : E3 → ℝ)) K)
    (hw : Cov141.WOk volume (Cov141.cv volume (D.ρ : E3 → ℝ)) W)
    (h0 : |36 * ∫ x : E3, BMS.covariancePower L D.Δ
      ⟨noiseCovariance D L 0, noiseCovariance D L 1⟩ 2 x| ≤ K₀ * Real.log L)
    (href : |Cov141.referenceA volume (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ)) L| ≤
      Kᵣ * Real.log L) :
    let A := Cov141.referenceA volume (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ)) L
    let C := max ((K₀ + Kᵣ) * Real.log L)
      (288 * (((L : ℝ) ^ (2 * D.Δ)) ^ 2 + 1) * (K * W * (W * K + K)))
    0 ≤ C ∧ ∀ i : ℕ,
      |(36 * ∫ x : E3, BMS.covariancePower L D.Δ
        ⟨noiseCovariance D L i, noiseCovariance D L (i + 1)⟩ 2 x) - A| ≤
        C * ((L : ℝ) ^ (2 * i))⁻¹ := by
  dsimp only
  have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hK := hu.K0
  have hW := hw.W0
  constructor
  · exact (by positivity : 0 ≤ 288 * (((L : ℝ) ^ (2 * D.Δ)) ^ 2 + 1) *
      (K * W * (W * K + K))).trans (le_max_right _ _)
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Nat.mul_zero, pow_zero, inv_one, mul_one]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ K₀ * Real.log L + Kᵣ * Real.log L := add_le_add h0 href
      _ = (K₀ + Kᵣ) * Real.log L := (add_mul _ _ _).symm
      _ ≤ _ := le_max_left _ _
  · exact (noiseCovariance_referenceA_gap D P hL h180 hΔ₁ hΔ₂ hu hw hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 (pow_nonneg hL0 _)))

end ConformalPhi4.Flow.FC

