import ConformalPhi4.LinkLaw
import ConformalPhi4.PremiseMollifier
import ConformalPhi4.PremiseFourier
import ConformalPhi4.PremiseShell
import ConformalPhi4.Cov141Pos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace ConformalPhi4.Flow.FC

open CD FourCov

private lemma norm_le_euclidean (x : E3) : ‖x‖ ≤ ‖(WithLp.toLp 2 x : R3)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : R3) i)

private noncomputable def fromEuclidean (f : R3 → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) : Sm :=
  ⟨fun x => f (WithLp.toLp 2 x), hf.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff⟩

private theorem normalized_bump (D : CD) (e : R3) (t : ℝ) (ht : 0 < t) :
    ∃ D' : CD, D'.ρ = D.ρ ∧ D'.Δ = D.Δ ∧ D'.g = t • D.g ∧
      noiseWeight (sch D'.g D'.gc) e (3 - 2 * D'.Δ) =
        t ^ 2 * noiseWeight (sch D.g D.gc) e (3 - 2 * D.Δ) := by
  let D' : CD :=
    { D with
      g := t • D.g
      gs := fun x hx => by
        change t * (D.g : E3 → ℝ) x = 0
        rw [D.gs x hx, mul_zero]
      ge := fun x => by
        change t * (D.g : E3 → ℝ) (-x) = t * (D.g : E3 → ℝ) x
        rw [D.ge x]
      g0 := fun x => mul_nonneg ht.le (D.g0 x)
      g1 := by
        change 0 < ∫ x, t * (D.g : E3 → ℝ) x
        rw [integral_const_mul]
        exact mul_pos ht D.g1 }
  have hsch : sch D'.g D'.gc = t • sch D.g D.gc := by
    ext x
    rfl
  exact ⟨D', rfl, rfl, rfl, by rw [hsch, noiseWeight_smul]⟩

/-- 归一化胞腔数据及随场维数一致的核上界。 -/
theorem exists_normalized_cd_uniform (ρ : Mollifier R3) :
    ∃ ℓ > 0, ∃ (r G : Sm) (Gmin Gmax : ℝ), Cs r ∧ Cs G ∧ 0 < Gmin ∧
      ∀ Δ ∈ Icc (7 / 10 : ℝ) (3 / 4), ∃ (D : CD) (t : ℝ),
        D.Δ = Δ ∧ RhoOf D ρ ℓ ∧ D.Nrm ∧ Rad (D.g : E3 → ℝ) ∧
        CD.n1 D.ρ = (∫ y : R3, |ρ.toFun y|) ∧
        Gmin ≤ t ∧ t ≤ Gmax ∧ D.g = t • G ∧ D.ρ = r := by
  obtain ⟨ℓ, hℓ, -, hρs⟩ := ρ.exists_small_support
  obtain ⟨g, hg, hgc, hgs, hgr, hgn, hg1⟩ := exists_radial_noise_bump
  let r := fromEuclidean (ρ.scaled hℓ).toFun (ρ.scaled hℓ).smooth
  let G := fromEuclidean g hg
  have hrs (x : E3) (hx : 1 / 16 < ‖x‖) : (r : E3 → ℝ) x = 0 :=
    hρs _ (hx.trans_le (norm_le_euclidean x))
  have hrc : Cs r := HasCompactSupport.intro (isCompact_closedBall (0 : E3) (1 / 16))
    fun x hx => hrs x (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)
  have hGs (x : E3) (hx : 1 / 4 < ‖x‖) : (G : E3 → ℝ) x = 0 :=
    hgs _ (hx.le.trans (norm_le_euclidean x))
  have hGc : Cs G := HasCompactSupport.intro (isCompact_closedBall (0 : E3) (1 / 4)) fun x hx =>
    hGs x (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)
  let e : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hG1 : 0 < ∫ x : E3, (G : E3 → ℝ) x := by rw [← int_R3]; exact hg1
  have hschG : 0 < ∫ x : R3, sch G hGc x := by
    simp only [sch_apply, int_R3]
    exact hG1
  obtain ⟨lo, hi, hlo, hM⟩ := noiseWeight_uniform (sch G hGc) he hschG
  have hhi : 0 < hi := hlo.trans_le ((hM 1 (by constructor <;> norm_num)).1.trans
    (hM 1 (by constructor <;> norm_num)).2)
  refine ⟨ℓ, hℓ, r, G, (Real.sqrt hi)⁻¹, (Real.sqrt lo)⁻¹, hrc, hGc,
    inv_pos.mpr (Real.sqrt_pos.2 hhi), ?_⟩
  intro Δ hΔ
  let D : CD :=
    { ρ := r
      g := G
      Δ := Δ
      ρs := hrs
      gs := hGs
      ρe := fun x => (ρ.scaled hℓ).invariant (LinearIsometryEquiv.neg ℝ) (WithLp.toLp 2 x)
      ge := fun x => hgr _ _ (norm_neg _)
      ρ1 := by rw [← int_R3]; exact (ρ.scaled hℓ).integral_eq_one
      g0 := fun x => hgn _
      g1 := hG1
      hΔ := by linarith [hΔ.1]
      hΔ' := by linarith [hΔ.2] }
  let a := 3 - 2 * Δ
  have ha : a ∈ Icc (1 : ℝ) 2 := ⟨by dsimp [a]; linarith [hΔ.2], by dsimp [a]; linarith [hΔ.1]⟩
  let M := noiseWeight (sch G hGc) e a
  obtain ⟨hloM, hMhi⟩ := hM a ha
  have hM0 : 0 < M := hlo.trans_le hloM
  let t := (Real.sqrt M)⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.2 hM0)
  obtain ⟨D', hρ', hΔ', hg', hnorm⟩ := normalized_bump D e t ht
  have hnr : D'.Nrm := by
    change noiseWeight (sch D'.g D'.gc) e (3 - 2 * D'.Δ) = 1
    rw [hnorm]
    change t ^ 2 * M = 1
    rw [show t ^ 2 = (Real.sqrt M ^ 2)⁻¹ by exact inv_pow _ _, Real.sq_sqrt hM0.le,
      inv_mul_cancel₀ hM0.ne']
  refine ⟨D', t, hΔ', ?_, hnr, ?_, ?_, ?_, ?_, hg', hρ'⟩
  · intro y
    rw [hρ']
    rfl
  · intro x y hxy
    rw [hg']
    exact congrArg (t * ·) (hgr _ _ (by
      rw [← eu_ofLp (WithLp.toLp 2 x : R3), ← eu_ofLp (WithLp.toLp 2 y : R3)]
      exact hxy))
  · rw [hρ', CD.n1, ← int_R3]
    exact ρ.scaled_abs_integral hℓ
  · exact inv_anti₀ (Real.sqrt_pos.2 hM0) (Real.sqrt_le_sqrt hMhi)
  · exact inv_anti₀ (Real.sqrt_pos.2 hlo) (Real.sqrt_le_sqrt hloM)

/-- 归一化胞腔数据，其中磨光后的 ρ 在整个 Δ 区间上固定。 -/
theorem exists_normalized_cd (ρ : Mollifier R3) :
    ∃ ℓ > 0, ∃ (G : Sm) (Gmin Gmax : ℝ), Cs G ∧ 0 < Gmin ∧
      ∀ Δ ∈ Icc (7 / 10 : ℝ) (3 / 4), ∃ (D : CD) (t : ℝ),
        D.Δ = Δ ∧ RhoOf D ρ ℓ ∧ D.Nrm ∧ Rad (D.g : E3 → ℝ) ∧
        CD.n1 D.ρ = (∫ y : R3, |ρ.toFun y|) ∧
        Gmin ≤ t ∧ t ≤ Gmax ∧ D.g = t • G := by
  obtain ⟨ℓ, hℓ, r, G, lo, hi, _, hG, hlo, hD⟩ := exists_normalized_cd_uniform ρ
  refine ⟨ℓ, hℓ, G, lo, hi, hG, hlo, fun Δ hΔ => ?_⟩
  obtain ⟨D, t, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _⟩ := hD Δ hΔ
  exact ⟨D, t, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

theorem normalized_cd_LK {D : CD} {ρ : Mollifier R3} {L : ℕ}
    (hρ : CD.n1 D.ρ = (∫ y : R3, |ρ.toFun y|))
    (hL : (2 * (1 + ∫ y : R3, |ρ.toFun y|)) ^ 5 ≤ (L : ℝ)) :
    (2 * D.Kρ) ^ 5 ≤ (L : ℝ) := by
  simpa only [CD.Kρ, hρ] using hL

theorem n1_smul (t : ℝ) (g : Sm) : CD.n1 (t • g) = |t| * CD.n1 g := by
  simp only [CD.n1]
  rw [← integral_const_mul]
  congr 1
  funext x
  exact abs_mul t ((g : E3 → ℝ) x)

theorem sg_scale_le {D : CD} {G : Sm} {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M)
    (hg : D.g = t • G) (hG : Cs G) (l : List (Fin 3)) :
    D.sg l ≤ M * CD.supAbs (pw l G) := by
  apply D.sg_le
  intro x
  have hscale : t • G = scl t 1 G := by ext y; simp [scl_apply]
  rw [hg, hscale, pw_scl, scl_apply, one_pow, mul_one, one_smul, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul htM (CD.le_supAbs (pw_cpt hG l) x) (abs_nonneg _) (ht.trans htM)

theorem Mi_zero_eq (D : CD) (L : ℕ) (l : List (Fin 3)) :
    D.Mi L l 0 = (D.sρ l * CD.n1 D.g) ^ 2 *
      ((L : ℝ) ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ)) := by
  have hd : 0 < 3 - 2 * D.Δ := by linarith [D.hΔ']
  have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  unfold CD.Mi
  simp only [CD.Tl, if_true]
  calc
    _ = ∫ τ in Ioc 0 (L : ℝ), (D.sρ l * CD.n1 D.g) ^ 2 * τ ^ (2 - 2 * D.Δ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      simp only [CD.mb, if_true, abs_of_pos hτ.1, mul_pow, sq_abs]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hL',
        integral_rpow (Or.inl (by linarith)), show 2 - 2 * D.Δ + 1 = 3 - 2 * D.Δ by ring,
        Real.zero_rpow hd.ne', sub_zero]

theorem Ck_uniform {D : CD} {L : ℕ} (hL : 1 ≤ L) (l : List (Fin 3))
    (hΔ : D.Δ ∈ Icc (7 / 10 : ℝ) (3 / 4)) {a b c e : ℝ}
    (ha : D.sρ l ≤ a) (hb : CD.n1 D.g ≤ b) (hc : CD.n1 D.ρ ≤ c) (he : D.sg l ≤ e) :
    D.Ck L l ≤ √((a * b) ^ 2 * (L : ℝ) ^ 2) + c * e * √(L : ℝ) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : 1 ≤ 3 - 2 * D.Δ := by linarith [hΔ.2]
  have hp' : 3 - 2 * D.Δ ≤ 2 := by linarith [hΔ.1]
  have h₁ := (div_le_self (Real.rpow_nonneg (zero_le_one.trans hL') _) hp).trans
    (Real.rpow_le_rpow_of_exponent_le hL' hp')
  rw [Real.rpow_two] at h₁
  have hab : D.sρ l * CD.n1 D.g ≤ a * b :=
    mul_le_mul ha hb (CD.n1_nonneg _) ((D.sρ_nonneg l).trans ha)
  have hce : CD.n1 D.ρ * D.sg l ≤ c * e :=
    mul_le_mul hc he (D.sg_nonneg l) ((CD.n1_nonneg _).trans hc)
  unfold CD.Ck
  rw [Mi_zero_eq D L l, abs_of_nonneg (mul_nonneg (CD.n1_nonneg _) (D.sg_nonneg l))]
  refine add_le_add (Real.sqrt_le_sqrt ?_) (mul_le_mul_of_nonneg_right hce (Real.sqrt_nonneg _))
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (D.sρ_nonneg l) (CD.n1_nonneg _)) hab 2) h₁
    (by positivity) (sq_nonneg _)

/-- 核 S 的平滑化表示，使用规范化的空间变量。 -/
theorem shellKernel_eq (D : CD) (τ : ℝ) (z : E3) :
    (D.S τ : E3 → ℝ) z =
      τ ^ (-D.Δ - 2) * Cov141.sm volume D.ρ τ⁻¹ D.g (τ⁻¹ • z) := by
  change τ ^ (-D.Δ - 2) * (cvl D.ρ (D.gt τ) : E3 → ℝ) z = _
  rw [cvl_apply D.ρc]
  congr 1
  unfold Cov141.sm
  apply integral_congr_ae
  filter_upwards with y
  rw [CD.gt, scl_apply, one_mul, smul_sub]

/-- 白噪声内积的空间切片。τ 项留下 τ^(-2Δ-1)，空间项正是 Gk_eq 的自卷积。 -/
theorem shellCovariance_slice (D : CD) {τ : ℝ} (hτ : 0 < τ) (x y : E3) :
    (∫ z : E3, (D.S τ : E3 → ℝ) (x - z) * (D.S τ : E3 → ℝ) (y - z)) =
      τ ^ (-(2 * D.Δ) - 1) *
        Cov141.cv volume (Cov141.sm volume D.ρ τ⁻¹ D.g) (τ⁻¹ • (x - y)) := by
  let f := Cov141.sm (volume : Measure E3) D.ρ τ⁻¹ D.g
  have hw : Cov141.WOk (volume : Measure E3) D.ρ (CD.n1 D.ρ) := by
    exact ⟨sm_cont _, D.ρe, fun z hz => D.ρs z (lt_trans (by norm_num) hz), D.ρ1, le_rfl⟩
  have hfe : ∀ z, f (-z) = f z := fun z => Cov141.sm_even hw D.ge _ z
  rw [smul_sub, Cov141.cv_pos hfe]
  let H : E3 → ℝ := fun z => f (τ⁻¹ • x - z) * f (τ⁻¹ • y - z)
  have hpoint : ∀ z : E3,
      (D.S τ : E3 → ℝ) (x - z) * (D.S τ : E3 → ℝ) (y - z) =
        (τ ^ (-D.Δ - 2) * τ ^ (-D.Δ - 2)) * H (τ⁻¹ • z) := by
    intro z
    simp only [shellKernel_eq D τ, H, f, smul_sub]
    ring
  rw [show (fun z : E3 => (D.S τ : E3 → ℝ) (x - z) * (D.S τ : E3 → ℝ) (y - z)) =
    (fun z : E3 => (τ ^ (-D.Δ - 2) * τ ^ (-D.Δ - 2)) * H (τ⁻¹ • z)) from funext hpoint]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume H τ,
    show Module.finrank ℝ E3 = 3 by simp, abs_of_pos (pow_pos hτ _), smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
  congr 1
  push_cast
  ring

/-- 正尺度壳的规范坐标协方差，识别为 Cov141 的 Gk。 -/
theorem normalized_shell_covariance (D : CD) {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (x y : E3) :
    r ^ (2 * D.Δ) *
      (∫ τ in Ioc r (r * L), ∫ z : E3, (D.S τ : E3 → ℝ) (r • x - z) *
        (D.S τ : E3 → ℝ) (r • y - z)) =
      Cov141.Gk volume (2 * D.Δ) (Cov141.cv volume D.g) (Cov141.cv volume D.ρ)
        L r⁻¹ (x - y) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hrL : r ≤ r * L := le_mul_of_one_le_right hr.le hL
  have hp : 1 ≤ 2 * D.Δ := by linarith [D.hΔ]
  have hgs : ∀ z, (1 / 4 : ℝ) < ‖z‖ → (D.g : E3 → ℝ) z = 0 := D.gs
  have hrs : ∀ z, (1 / 4 : ℝ) < ‖z‖ → (D.ρ : E3 → ℝ) z = 0 :=
    fun z hz => D.ρs z (lt_trans (by norm_num) hz)
  let F : ℝ → ℝ := fun t => t ^ (2 * D.Δ - 1) *
    Cov141.cv volume (Cov141.sm volume D.ρ (t * r⁻¹) D.g) (t • (x - y))
  have hF : Continuous F := by
    let w := Cov141.cv volume (D.ρ : E3 → ℝ)
    let u := Cov141.cv volume (D.g : E3 → ℝ)
    have hws : ∀ z, (1 / 2 : ℝ) < ‖z‖ → w z = 0 := by
      intro z hz
      rw [show w = Cov141.sm volume D.ρ 1 D.ρ from Cov141.cv_eq_sm]
      exact Cov141.sm_supp hrs hrs 1 (by norm_num; linarith)
    have huw : Continuous u := Cov141.cv_cont (sm_cont _) hgs
    have hww : Continuous w := Cov141.cv_cont (sm_cont _) hrs
    have hparam : Continuous (fun t : ℝ =>
        ∫ z in Metric.closedBall (0 : E3) (1 / 2 : ℝ),
          w z * u (t • (x - y) - (t * r⁻¹) • z)) :=
      continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _)
    have hFint : F = fun t => t ^ (2 * D.Δ - 1) *
        ∫ z in Metric.closedBall (0 : E3) (1 / 2 : ℝ), w z * u (t • (x - y) - (t * r⁻¹) • z) := by
      funext t
      unfold F
      rw [← Cov141.cv_sm (sm_cont _) (sm_cont _) hgs hrs, Cov141.sm]
      congr 1
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [hws z hz, zero_mul]
    rw [hFint]
    exact (Real.continuous_rpow_const (by linarith [D.hΔ])).mul hparam
  have hpos (t : ℝ) (ht : t ∈ uIcc r (r * L)) : 0 < t := by
    rw [uIcc_of_le hrL] at ht
    exact hr.trans_le ht.1
  have hder (t : ℝ) (ht : t ∈ uIcc r (r * L)) :
      HasDerivAt (fun τ : ℝ => r * τ⁻¹) (r * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_inv (hpos t ht).ne').const_mul r
  have hderC : ContinuousOn (fun t : ℝ => r * -(t ^ 2)⁻¹) (uIcc r (r * L)) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun t ht =>
      (pow_pos (hpos t ht) _).ne').neg
  have hsub := intervalIntegral.integral_comp_mul_deriv hder hderC hF
  rw [mul_inv_cancel₀ hr.ne', show r * (r * L)⁻¹ = 1 / L by field_simp] at hsub
  conv_rhs at hsub => rw [intervalIntegral.integral_symm]
  rw [Cov141.Gk_eq hp (sm_cont _) (sm_cont _) hgs hrs]
  change _ = ∫ τ in (1 / L)..1, F τ
  rw [← neg_neg (∫ τ in (1 / L)..1, F τ), ← hsub,
    ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hrL,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ ht => ?_
  have htp : 0 < τ := hr.trans ht.1
  rw [shellCovariance_slice D htp]
  have hsmul : τ⁻¹ • (r • x - r • y) = (r * τ⁻¹) • (x - y) := by
    rw [← smul_sub, smul_smul, mul_comm τ⁻¹ r]
  have hscale : r * τ⁻¹ * r⁻¹ = τ⁻¹ := by field_simp
  change _ = -(F (r * τ⁻¹) * (r * -(τ ^ 2)⁻¹))
  dsimp only [F]
  rw [hscale, hsmul, Real.mul_rpow hr.le (inv_nonneg.2 htp.le),
    Real.inv_rpow htp.le, ← Real.rpow_neg htp.le, ← Real.rpow_natCast, ← Real.rpow_neg htp.le]
  let U := Cov141.cv volume (Cov141.sm volume D.ρ τ⁻¹ D.g) ((r * τ⁻¹) • (x - y))
  have he₁ : r ^ (2 * D.Δ - 1) * r = r ^ (2 * D.Δ) := by
    conv_lhs =>
      arg 2
      rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have he₂ : τ ^ (-(2 * D.Δ - 1)) * τ ^ (-2 : ℝ) = τ ^ (-(2 * D.Δ) - 1) := by
    rw [← Real.rpow_add htp]
    congr 1
    ring
  change r ^ (2 * D.Δ) * (τ ^ (-(2 * D.Δ) - 1) * U) =
    -(r ^ (2 * D.Δ - 1) * τ ^ (-(2 * D.Δ - 1)) * U * (r * -τ ^ (-2 : ℝ)))
  rw [← he₁, ← he₂]
  ring

/-- 第零层的规范坐标 Wick 方差，由归一化白噪声核在原点的平方积分给出。 -/
theorem bare_wick_of_normalized_cd {D : CD} {ρ : Mollifier R3} {a ℓ : ℝ}
    (ha : 0 < a) (hℓ : 0 < ℓ) (hρ : RhoOf D ρ ℓ) (hR : Rad (D.g : E3 → ℝ))
    (hN : D.Nrm) :
    (∫ p : ℝ × E3, D.kS [] 0 p ^ 2) = (a * ℓ) ^ (2 * D.Δ) * ρ.wickConst D.Δ ha := by
  classical
  let S : Finset E3 := {0}
  let t : S → ℝ := fun _ => 1
  let : Unique S := ⟨⟨0, Finset.mem_singleton_self _⟩, fun x =>
    Subtype.ext (Finset.mem_singleton.1 x.property)⟩
  have hsum : D.hsum S t = hsc D.ρ D.ρc 0 := by
    ext y
    rw [D.hsum_apply, Fintype.sum_unique]
    simp only [t, one_mul]
    rfl
  have h := D.kS_cov hR hN S t
  rw [hsum] at h
  simp only [Fintype.sum_unique, t, one_mul] at h
  have h' : (∫⁻ p : ℝ × E3, ENNReal.ofReal (D.kS [] 0 p ^ 2)) =
      ENNReal.ofReal (covForm D.Δ (hsc D.ρ D.ρc 0)) := h
  rw [← ofReal_integral_eq_lintegral_ofReal
    (by
      simp only [pow_two]
      exact (D.kS_mem [] 0).integrable_mul (D.kS_mem [] 0))
    (ae_of_all _ fun p => sq_nonneg _)] at h'
  have hc : hsc D.ρ D.ρc 0 =
    ((ρ.scaled hℓ).hasCompactSupport_shift one_pos 0).toSchwartzMap
      ((ρ.scaled hℓ).contDiff_shift 1 0) := by
    ext y
    rw [hsc_apply]
    change (D.ρ : E3 → ℝ) (0 - WithLp.ofLp y) = (ρ.scaled hℓ).shift 1 0 y
    simpa [Mollifier.shift, Mollifier.scaled_apply] using hρ (-y)
  rw [hc] at h'
  change ENNReal.ofReal (∫ p : ℝ × E3, D.kS [] 0 p ^ 2) =
    ENNReal.ofReal ((ρ.scaled hℓ).wickConst D.Δ one_pos) at h'
  rw [scaled_bare_wick ρ D.Δ ha hℓ] at h'
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) ?_).1 h'
  apply mul_nonneg (Real.rpow_nonneg (mul_pos ha hℓ).le _)
  unfold Mollifier.wickConst covForm
  exact integral_nonneg fun _ => by positivity

end ConformalPhi4.Flow.FC
