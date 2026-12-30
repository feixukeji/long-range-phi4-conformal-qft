import ConformalPhi4.PremiseCovarianceSeries
import ConformalPhi4.PremiseCovarianceReflection
import ConformalPhi4.PremiseBareCovariance

/-! Concrete covariance data for the appendix B interface. -/

open MeasureTheory Finset Set Filter Topology

namespace ConformalPhi4.Flow.FC

open BMS

private noncomputable def shellBound (ρ₀ G : Sm) (M : ℝ) (l : List (Fin 3)) : ℝ :=
  CD.supAbs (pw l ρ₀) * (M * CD.n1 G) + CD.n1 ρ₀ * (M * CD.supAbs (pw l G))

private theorem cd_cS_le_shellBound {D : CD} {ρ₀ G : Sm} {t M : ℝ} (hρ : D.ρ = ρ₀)
    (hg : D.g = t • G) (ht : 0 ≤ t) (htM : t ≤ M) (hG : Cs G) (l : List (Fin 3)) :
    D.cS l ≤ shellBound ρ₀ G M l := by
  have hn : CD.n1 D.g ≤ M * CD.n1 G := by
    rw [hg, n1_smul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right htM (CD.n1_nonneg _)
  have hs := sg_scale_le ht htM hg hG l
  unfold CD.cS shellBound
  rw [abs_of_nonneg (mul_nonneg (D.sρ_nonneg l) (CD.n1_nonneg _)),
    abs_of_nonneg (mul_nonneg (CD.n1_nonneg _) (D.sg_nonneg l))]
  refine add_le_add ?_ ?_
  · simpa [CD.sρ, hρ] using mul_le_mul_of_nonneg_left hn (D.sρ_nonneg l)
  · simpa [hρ] using mul_le_mul_of_nonneg_left hs (CD.n1_nonneg D.ρ)

private theorem shellBound_nonneg {ρ₀ G : Sm} (hρ₀ : Cs ρ₀) (hG : Cs G) {M : ℝ} (hM : 0 ≤ M)
    (l : List (Fin 3)) : 0 ≤ shellBound ρ₀ G M l := by
  have h₁ := (abs_nonneg _).trans (CD.le_supAbs (pw_cpt hρ₀ l) 0)
  have h₂ := (abs_nonneg _).trans (CD.le_supAbs (pw_cpt hG l) 0)
  unfold shellBound
  exact add_nonneg (mul_nonneg h₁ (mul_nonneg hM (CD.n1_nonneg _)))
    (mul_nonneg (CD.n1_nonneg _) (mul_nonneg hM h₂))

private theorem wd_length_add_ge_two {a b : MultiIndex} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 ≤ (wd (a + b)).length := by
  have hnonzero (d : MultiIndex) (hd : d ≠ 0) : 1 ≤ d 0 + d 1 + d 2 := by
    by_contra h
    have h0 : d 0 = 0 := by omega
    have h1 : d 1 = 0 := by omega
    have h2 : d 2 = 0 := by omega
    exact hd (funext fun i => by fin_cases i <;> assumption)
  rw [wd_len]
  simp only [Pi.add_apply]
  have ha' := hnonzero a ha
  have hb' := hnonzero b hb
  omega

/-- On positive layers the concrete shell is the shell used in Cov141. -/
theorem noiseGamma_eq_Gk (D : CD) {L : ℕ} (hL : 1 ≤ L) {i : ℕ} (hi : i ≠ 0) (x : E3) :
    noiseGamma D L i x = Cov141.Gk volume (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ))
      (Cov141.cv volume (D.ρ : E3 → ℝ)) L ((L : ℝ) ^ i)⁻¹ x := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hr : (0 : ℝ) < (L : ℝ) ^ i := pow_pos hp _
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h := normalized_shell_covariance D hr hLr x 0
  simpa only [noiseGamma, CD.Tl, if_neg hi, pow_succ, smul_zero, zero_sub, sub_zero] using h

set_option maxHeartbeats 1500000 in
open Classical in
/-- Fixing the mollifier, reference bump, and amplitude bound fixes a common C1–C5 constant
for all normalized noise layers. -/
theorem exists_covarianceData_uniform (σ : ℕ) (ρ₀ G : Sm) (hρ₀ : Cs ρ₀) (hG : Cs G)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K₁ > 0, ∀ (D : CD) (P : CPar) (ρ : Mollifier R3) (ℓ t ε : ℝ) (L : ℕ)
      (hL : Odd L), 180 ≤ L → RhoOf D ρ ℓ → Rad (D.g : E3 → ℝ) →
      D.ρ = ρ₀ → D.g = t • G → 0 ≤ t → t ≤ M →
      (7 / 10 : ℝ) ≤ D.Δ → D.Δ = scalingDimension ε → D.Δ ≤ 3 / 4 →
      ∀ i : ℕ, ∃ data : CovarianceData K₁ σ L ε,
        (data.Γ : E3 → ℝ) = noiseGamma D L i ∧
        (data.C : E3 → ℝ) = noiseCovariance D L i ∧
        (data.Cp : E3 → ℝ) = noiseCovariance D L (i + 1) ∧ Nonempty (FluctuationLaw data) := by
  let B := shellBound ρ₀ G M
  let S := (mi σ).filter (· ≠ 0)
  let Kγ := 8 * B [] ^ 2
  let Kint := ∑ a ∈ S, ∑ b ∈ S, 4 * (B [] * B (wd (a + b)))
  let Korg := ∑ a ∈ S, 2 * (B [] * B (wd (a + a)))
  let Kcov := ∑ a ∈ mi 2, 4 * (B [] * B (wd a))
  let K₁ := 1 + Kγ + Kint + Korg + Kcov
  have hB (l) : 0 ≤ B l := shellBound_nonneg hρ₀ hG hM l
  have hKγ : 0 ≤ Kγ := by dsimp [Kγ]; positivity
  have hKint : 0 ≤ Kint := sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (by norm_num) (mul_nonneg (hB _) (hB _))
  have hKorg : 0 ≤ Korg := sum_nonneg fun a _ => mul_nonneg (by norm_num) (mul_nonneg (hB _) (hB _))
  have hKcov : 0 ≤ Kcov := sum_nonneg fun a _ => mul_nonneg (by norm_num) (mul_nonneg (hB _) (hB _))
  refine ⟨K₁, by dsimp only [K₁]; linarith, ?_⟩
  intro D P ρ ℓ t ε L hL h180 hρ hR hρeq hgeq ht htM hΔ₁ hΔ hΔ₂ i
  let Γ := noiseGammaSmooth D P hL h180 i
  obtain ⟨C, hC, hCb⟩ := noiseCovariance_smooth D P hL h180 hΔ₁ hΔ₂ i
  obtain ⟨Cp, hCp, hCpb⟩ := noiseCovariance_smooth D P hL h180 hΔ₁ hΔ₂ (i + 1)
  have hscale (l) : 0 ≤ D.cS l ∧ D.cS l ≤ B l := ⟨D.cS_nonneg _, cd_cS_le_shellBound hρeq hgeq ht htM hG _⟩
  have hprod (l) : D.cS [] * D.cS l ≤ B [] * B l :=
    mul_le_mul (hscale []).2 (hscale l).2 (hscale l).1 (hB [])
  have hsquare : D.cS [] ^ 2 ≤ B [] ^ 2 := pow_le_pow_left₀ (hscale []).1 (hscale []).2 _
  have hp : 2 * D.Δ = (3 - ε) / 2 := by rw [hΔ]; unfold scalingDimension; ring
  have hp' : -(3 - ε) / 2 = -(2 * D.Δ) := by rw [hp]; ring
  have hK : 8 * B [] ^ 2 ≤ K₁ := by change Kγ ≤ K₁; dsimp only [K₁]; linarith
  let data : CovarianceData K₁ σ L ε := by
    refine ⟨Γ, C, Cp, noiseGamma_positive D P hL h180 i,
      noiseGamma_reflect D hR hρ L i, (fun x hx => noiseGamma_euclidean_support D (L := L) (by omega) i hx),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine LE.le.trans (b := Kint) (sum_le_sum (fun a ha => sum_le_sum fun b hb => ?_)) ?_
      · rw [pa_wd]
        exact (noiseGamma_pw_L1 D P hL h180 hΔ₁ hΔ₂ i _
          (wd_length_add_ge_two (mem_filter.1 ha).2 (mem_filter.1 hb).2)).trans
          (mul_le_mul_of_nonneg_left (hprod _) (by norm_num))
      · change Kint ≤ K₁
        dsimp only [K₁]
        linarith
    · refine LE.le.trans (b := Korg) (sum_le_sum (fun a ha => ?_)) ?_
      · rw [pa_wd]
        exact (noiseGamma_pw_sup D P hL h180 hΔ₁ hΔ₂ i _ 0).trans
          (mul_le_mul_of_nonneg_left (hprod _) (by norm_num))
      · change Korg ≤ K₁
        dsimp only [K₁]
        linarith
    · have hSqK : D.cS [] ^ 2 ≤ K₁ := hsquare.trans <|
        (by linarith [sq_nonneg (B [])] : B [] ^ 2 ≤ 8 * B [] ^ 2).trans hK
      have h := (noiseGamma_abs_mass D P hL h180 hΔ₂ i).trans
        (mul_le_mul_of_nonneg_right hSqK (Real.rpow_nonneg (Nat.cast_nonneg L) (3 - 2 * D.Δ)))
      rw [hp, show 3 - (3 - ε) / 2 = (3 + ε) / 2 by ring] at h
      exact h
    · have hk : D.cK [] ≤ 2 * D.cS [] ^ 2 := by
        unfold CD.cK
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (sq_nonneg (D.cS [])) (show 0 ≤ 3 / 4 - D.Δ by linarith)]
      exact (noiseGamma_origin_bound D (by omega) i).trans (by
        have := sq_nonneg (B [])
        linarith)
    · intro x
      rw [hC, hCp, hp']
      exact noiseCovariance_split D (by omega) i x
    · intro j x
      rw [hC]
      exact noiseCovariance_reflect D hR hρ L i j x
    · intro j x
      rw [hCp]
      exact noiseCovariance_reflect D hR hρ L (i + 1) j x
    · intro a ha x hx
      have hBudget : 4 * (B [] * B (wd a)) ≤ K₁ := by
        have ht := single_le_sum (f := fun a => 4 * (B [] * B (wd a)))
          (fun a _ => mul_nonneg (by norm_num) (mul_nonneg (hB _) (hB _))) ha
        refine ht.trans ?_
        change Kcov ≤ K₁
        dsimp only [K₁]
        linarith
      rw [pa_wd, pa_wd]
      exact ⟨(hCb _ _).trans ((mul_le_mul_of_nonneg_left (hprod _) (by norm_num)).trans hBudget),
        (hCpb _ _).trans ((mul_le_mul_of_nonneg_left (hprod _) (by norm_num)).trans hBudget)⟩
    · intro x hx hx'
      rw [← hp, hp']
      exact (noiseGamma_scaled_decay D P hL h180 hΔ₁ hΔ₂ i hx).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans hK)
          (Real.rpow_nonneg (norm_nonneg _) _))
  exact ⟨data, rfl, hC, hCp, ⟨fluctuationLawOfNoise D P hL h180 i data (fun _ => rfl)⟩⟩


/-- The normalized mollifier construction supplies one covariance constant before selecting
ε, L, and the layer. -/
theorem exists_normalized_covariance_family (ρ : Mollifier R3) (σ : ℕ) :
    ∃ ℓ > 0, ∃ K₁ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5),
      ∃ D : CD, D.Δ = scalingDimension ε ∧ RhoOf D ρ ℓ ∧ D.Nrm ∧ Rad (D.g : E3 → ℝ) ∧
        (CD.n1 D.ρ = ∫ y : R3, |ρ.toFun y|) ∧
        ∀ (P : CPar) (L : ℕ) (hL : Odd L), 180 ≤ L → ∀ i : ℕ,
          ∃ data : CovarianceData K₁ σ L ε,
            (data.Γ : E3 → ℝ) = noiseGamma D L i ∧
            (data.C : E3 → ℝ) = noiseCovariance D L i ∧
            (data.Cp : E3 → ℝ) = noiseCovariance D L (i + 1) ∧ Nonempty (FluctuationLaw data) := by
  obtain ⟨ℓ, hℓ, ρ₀, G, Gmin, Gmax, hρ₀, hG, hGmin, hfamily⟩ := exists_normalized_cd_uniform ρ
  have hzero : (3 / 4 : ℝ) ∈ Set.Icc (7 / 10 : ℝ) (3 / 4) := by constructor <;> norm_num
  obtain ⟨_, t₀, _, _, _, _, _, hlow, hhigh, _, _⟩ := hfamily (3 / 4) hzero
  have hGmax := (hGmin.trans_le hlow).trans_le hhigh
  obtain ⟨K₁, hK₁, hcov⟩ := exists_covarianceData_uniform σ ρ₀ G hρ₀ hG Gmax hGmax.le
  refine ⟨ℓ, hℓ, K₁, hK₁, fun ε hε => ?_⟩
  have hΔ : scalingDimension ε ∈ Set.Icc (7 / 10 : ℝ) (3 / 4) := by
    unfold scalingDimension
    exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨D, t, hd, hρ, hn, hr, hm, hlow', hhigh', hg, hρ'⟩ := hfamily (scalingDimension ε) hΔ
  refine ⟨D, hd, hρ, hn, hr, hm, fun P L hL h180 => ?_⟩
  exact hcov D P ρ ℓ t ε L hL h180 hρ hr hρ' hg (hGmin.le.trans hlow') hhigh'
    (hd.symm ▸ hΔ.1) hd (hd.symm ▸ hΔ.2)


/-- The positive-layer Wick covariances are the smoothed covariances of Cov141. -/
theorem noiseCovariance_pos_eq_Ck (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) {K W : ℝ}
    (hu : Cov141.UOk (Cov141.cv volume (D.g : E3 → ℝ)) K) (hw : Cov141.WOk volume (Cov141.cv volume (D.ρ : E3 → ℝ)) W)
    {i : ℕ} (hi : i ≠ 0) (x : E3) : noiseCovariance D L i x =
      Cov141.Ck volume (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ)) (Cov141.cv volume (D.ρ : E3 → ℝ)) ((L : ℝ) ^ i)⁻¹ x := by
  let p := 2 * D.Δ
  let lam := (L : ℝ) ^ (-p)
  let a := (L : ℝ)⁻¹
  let C (j : ℕ) : E3 → ℝ := Cov141.Ck volume p (Cov141.cv volume (D.g : E3 → ℝ)) (Cov141.cv volume (D.ρ : E3 → ℝ)) ((L : ℝ) ^ j)⁻¹
  let F (j : ℕ) (z : E3) := noiseCovariance D L j z - C j z
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hlam₀ : 0 ≤ lam := Real.rpow_nonneg hLp.le _
  have hlam₁ : lam < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL₁ (by linarith)
  have hF (j : ℕ) (hj : j ≠ 0) (z : E3) : F j z = lam * F (j + 1) (a • z) := by
    have he := Cov141.lemma_14_1_a hu hw hp hLp ((L : ℝ) ^ j)⁻¹ z
    have hscale : ((L : ℝ) ^ j)⁻¹ / L = ((L : ℝ) ^ (j + 1))⁻¹ := by rw [pow_succ, mul_inv, div_eq_mul_inv]
    rw [hscale, ← noiseGamma_eq_Gk D (by omega) hj] at he
    change C j z = noiseGamma D L j z + lam * C (j + 1) (a • z) at he
    dsimp only [F]
    rw [noiseCovariance_split D (by omega) j z, he]
    dsimp only [lam, p, a]
    ring
  have htel (n : ℕ) : F i x = lam ^ n * F (i + n) ((a ^ n) • x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hF (i + n) (by omega), pow_succ, smul_smul, mul_comm a (a ^ n), mul_assoc]
      rfl
  have hnorm (j : ℕ) (z : E3) : |F j z| ≤ 4 * D.cS [] ^ 2 + W * K := by
    obtain ⟨B, hB, hbound⟩ := noiseCovariance_smooth D P hL h180 hΔ₁ hΔ₂ j
    have hB' := hbound [] z
    rw [pw_nil, hB, ← pow_two] at hB'
    exact (abs_sub _ _).trans (add_le_add hB' (Cov141.lemma_14_1_c0 hu hw hp _ _))
  have hle (n : ℕ) : |F i x| ≤ lam ^ n * (4 * D.cS [] ^ 2 + W * K) := by
    rw [htel n, abs_mul, abs_of_nonneg (pow_nonneg hlam₀ _)]
    exact mul_le_mul_of_nonneg_left (hnorm _ _) (pow_nonneg hlam₀ _)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀ hlam₁).mul_const (4 * D.cS [] ^ 2 + W * K)
  have ht : Tendsto (fun n : ℕ => lam ^ n * (4 * D.cS [] ^ 2 + W * K)) atTop (𝓝 0) := by simpa using hlim
  have hzero : |F i x| ≤ 0 := ge_of_tendsto' ht hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

end ConformalPhi4.Flow.FC
