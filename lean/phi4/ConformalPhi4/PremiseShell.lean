import ConformalPhi4.PremiseReference
import ConformalPhi4.PremiseMollifier
import ConformalPhi4.PremiseFourier
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! 把正径向白噪声核的自卷积接入参照协方差的 C6。 -/

open MeasureTheory
open scoped ContDiff Convolution SchwartzMap

namespace ConformalPhi4.Flow.FC

/-- 参照壳核 `u = G * G`。 -/
noncomputable def noiseShell (G : R3 → ℝ) : R3 → ℝ :=
  G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G

lemma noiseShell_apply (G : R3 → ℝ) (x : R3) :
    noiseShell G x = ∫ y, G y * G (x - y) := rfl

/-- 核的正幅度的平方是壳协方差的幅度。 -/
lemma noiseShell_mul (c : ℝ) (G : R3 → ℝ) (x : R3) :
    noiseShell (fun y => c * G y) x = c ^ 2 * noiseShell G x := by
  rw [noiseShell_apply, noiseShell_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

/-- 光滑、偶、非负且非零的白噪声核给出满足 C6 的壳核。 -/
theorem noiseShell_reference {G : R3 → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hc : HasCompactSupport G)
    (hs : ∀ x, (1 / 4 : ℝ) ≤ ‖x‖ → G x = 0)
    (he : ∀ x, G (-x) = G x) (hn : ∀ x, 0 ≤ G x) (hG1 : 0 < ∫ x, G x) :
    ∃ K B : ℝ, 0 ≤ K ∧ Cov141.UOk (noiseShell G) K ∧ 0 < B ∧
      ∀ (L ε : ℝ), 1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
        Real.log L / B ≤ Cov141.referenceA volume ((3 - ε) / 2) (noiseShell G) L ∧
        Cov141.referenceA volume ((3 - ε) / 2) (noiseShell G) L ≤ B * Real.log L := by
  have hCs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (noiseShell G) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hG hG.continuous.locallyIntegrable
  have hes : ∀ x, noiseShell G (-x) = noiseShell G x := by
    intro x
    rw [noiseShell_apply, ← integral_neg_eq_self (fun y => G y * G (-x - y)) volume,
      noiseShell_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change G (-y) * G (-x - -y) = G y * G (x - y)
    rw [he, show -x - -y = -(x - y) by abel, he]
  have hss : ∀ x : R3, 1 / 2 ≤ ‖x‖ → noiseShell G x = 0 := by
    intro x hx
    rw [noiseShell_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    change G y * G (x - y) = 0
    by_cases hy : (1 / 4 : ℝ) ≤ ‖y‖
    · rw [hs y hy, zero_mul]
    · have hxy : (1 / 4 : ℝ) ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      rw [hs _ hxy, mul_zero]
  have hCc : HasCompactSupport (noiseShell G) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (1 / 2)) fun x hx => hss x (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le)
  have hns (x : R3) : 0 ≤ noiseShell G x := by
    rw [noiseShell_apply]
    exact integral_nonneg fun y => mul_nonneg (hn y) (hn _)
  have hs0 : 0 < noiseShell G 0 := by
    have hx : ∃ x, G x ≠ 0 := by
      by_contra! hzero
      simp [hzero] at hG1
    obtain ⟨x, hx⟩ := hx
    simp only [noiseShell_apply, zero_sub, he]
    refine integral_pos_of_integrable_nonneg_nonzero (hG.continuous.mul hG.continuous)
      ((hG.continuous.mul hG.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun y => mul_nonneg (hn y) (hn y)) (mul_ne_zero hx hx)
  have hC4 : ContDiff ℝ 4 (noiseShell G) :=
    hCs.of_le (WithTop.coe_le_coe.mpr (show (4 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨K, hK, hU⟩ := Cov141.uOk_of_smooth hC4 hCc hes hss
  obtain ⟨B, hB, hbound⟩ := Cov141.referenceA_log_bounds (volume : Measure R3)
    (by simp) hU hns hs0
  exact ⟨K, B, hK, hU, hB, hbound⟩

/-- 自卷积的振幅变化在四次流系数中产生四次幂。 -/
theorem referenceA_noiseShell_mul (G : R3 → ℝ) (t p L : ℝ) :
    Cov141.referenceA volume p (noiseShell (fun x => t * G x)) L =
      t ^ 4 * Cov141.referenceA volume p (noiseShell G) L := by
  have hPU (x : R3) : Cov141.PU p (noiseShell (fun x => t * G x)) 0 1 x =
      t ^ 2 * Cov141.PU p (noiseShell G) 0 1 x := by
    rw [Cov141.PU, Cov141.PU, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [noiseShell_mul]
    ring
  unfold Cov141.referenceA
  simp_rw [hPU]
  have hmul : ∀ x : R3,
      (L ^ p * (t ^ 2 * Cov141.PU p (noiseShell G) 0 1 (L • x))) ^ 2 -
        (t ^ 2 * Cov141.PU p (noiseShell G) 0 1 x) ^ 2 =
      t ^ 4 * ((L ^ p * Cov141.PU p (noiseShell G) 0 1 (L • x)) ^ 2 -
        (Cov141.PU p (noiseShell G) 0 1 x) ^ 2) := fun x => by ring
  simp_rw [hmul, integral_const_mul]
  ring

/-- 振幅落在固定正区间内时，C6 的常数可取一致。 -/
theorem referenceA_noiseShell_uniform (G : R3 → ℝ) {lo hi B : ℝ}
    (hlo : 0 < lo) (hB : 0 < B)
    (hbase : ∀ (L ε : ℝ), 1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
      Real.log L / B ≤ Cov141.referenceA volume ((3 - ε) / 2) (noiseShell G) L ∧
      Cov141.referenceA volume ((3 - ε) / 2) (noiseShell G) L ≤ B * Real.log L) :
    ∃ B' > 0, ∀ t ∈ Set.Icc lo hi, ∀ (L ε : ℝ),
      1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
      Real.log L / B' ≤ Cov141.referenceA volume ((3 - ε) / 2) (noiseShell (fun x => t * G x)) L ∧
      Cov141.referenceA volume ((3 - ε) / 2) (noiseShell (fun x => t * G x)) L ≤ B' * Real.log L := by
  let B' := max (B / lo ^ 4) (hi ^ 4 * B)
  have hd : 0 < B / lo ^ 4 := by positivity
  refine ⟨B', hd.trans_le (le_max_left _ _), ?_⟩
  intro t ht L ε hL hε hε1 hs
  rw [referenceA_noiseShell_mul]
  obtain ⟨ha, ha'⟩ := hbase L ε hL hε hε1 hs
  have hlog := Real.log_nonneg hL
  have hlogB : 0 ≤ Real.log L / B := div_nonneg hlog hB.le
  have hpowLo : lo ^ (4 : ℕ) ≤ t ^ 4 := pow_le_pow_left₀ hlo.le ht.1 4
  have hpowHi : t ^ (4 : ℕ) ≤ hi ^ 4 := pow_le_pow_left₀ (hlo.le.trans ht.1) ht.2 4
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ Real.log L / (B / lo ^ 4) := div_le_div_of_nonneg_left hlog hd (le_max_left _ _)
      _ = lo ^ 4 * (Real.log L / B) := by rw [div_div_eq_mul_div, mul_comm (Real.log L), mul_div_assoc]
      _ ≤ _ := mul_le_mul hpowLo ha hlogB (pow_nonneg (hlo.le.trans ht.1) _)
  · calc
      _ ≤ hi ^ 4 * (B * Real.log L) :=
        mul_le_mul hpowHi ha' (hlogB.trans ha) (pow_nonneg (hlo.le.trans (ht.1.trans ht.2)) _)
      _ = (hi ^ 4 * B) * Real.log L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog

/-- 同一个白噪声核原型给出所有 ε 的归一化核和一致的 C6 常数。 -/
theorem exists_normalized_reference_shell :
    ∃ G : 𝓢(R3, ℝ), (∀ x, (1 / 4 : ℝ) ≤ ‖x‖ → G x = 0) ∧
      (∀ x y, ‖x‖ = ‖y‖ → G x = G y) ∧ (∀ x, 0 ≤ G x) ∧ 0 < (∫ x, G x) ∧
      ∃ lo hi B : ℝ, 0 < lo ∧ 0 < B ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∃ t ∈ Set.Icc lo hi,
        noiseWeight (t • G) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ((3 + ε) / 2) = 1 ∧
          ∀ L : ℝ, 1 ≤ L → ε * Real.log L ≤ 1 →
            Real.log L / B ≤
              Cov141.referenceA volume ((3 - ε) / 2) (noiseShell fun x => t * G x) L ∧
            Cov141.referenceA volume ((3 - ε) / 2) (noiseShell fun x => t * G x) L ≤
              B * Real.log L := by
  obtain ⟨g, hsm, hc, hs, hr, hn, h1⟩ := exists_radial_noise_bump
  let G := hc.toSchwartzMap hsm
  have hGe (x : R3) : g (-x) = g x := hr _ _ (norm_neg _)
  obtain ⟨_, K, _, _, hK, hbase⟩ := noiseShell_reference hsm hc hs hGe hn h1
  let e : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨lo, hi, hlo, hamp⟩ := exists_noise_amplitude G he h1
  obtain ⟨B, hB, hB'⟩ := referenceA_noiseShell_uniform g hlo hK hbase
  refine ⟨G, hs, hr, hn, h1, lo, hi, B, hlo, hB, ?_⟩
  intro ε hε
  have ha : (3 + ε) / 2 ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨t, ht, hT⟩ := hamp ((3 + ε) / 2) ha
  exact ⟨t, ht, hT, fun L hL hsL => hB' t ht L ε hL hε.1.le hε.2 hsL⟩

end ConformalPhi4.Flow.FC
