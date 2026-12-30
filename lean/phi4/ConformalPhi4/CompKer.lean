/-
引理 15.8 的核：第 `j ≥ 1` 层的噪声 `v(τ, y) = β_j 1_{(L^j, 2L^j]}(τ) f(y)` 产生的场是 `α_j * f`，

* `α_j` 光滑、偶、积分为 1，支在 `‖x‖ ≤ L^j` 中，`∫ |α_j| ≤ ∫ |ρ|`；
* `rep`：逐个胞腔的向量 `vec c f` 之和给出 `α_j * f`；
* `vec_norm`：`‖vec c f‖ ≤ (2/∫𝗀) L^{jΔ} sup_{Q_c} |f|`；
* `app_err`：`|α * f - f| ≤ 9 κ r² sup |∂²f|`。
-/
import ConformalPhi4.CellKer

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-- 偶核的二阶误差。 -/
theorem app_err {α f : Sm} (hα : Cs α) (he : ∀ x : E3, (α : E3 → ℝ) (-x) = (α : E3 → ℝ) x) (h1 : ∫ x : E3, (α : E3 → ℝ) x = 1)
    {r κ M : ℝ} (hs : ∀ x : E3, r < ‖x‖ → (α : E3 → ℝ) x = 0) (hκ : CD.n1 α ≤ κ) (hr : 0 ≤ r)
    (hM : ∀ ν ν' y, |(pd ν' (pd ν f) : E3 → ℝ) y| ≤ M) (x : E3) :
    |(cvl α f : E3 → ℝ) x - (f : E3 → ℝ) x| ≤ 9 * κ * r ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 x)
  have hαi : Integrable (α : E3 → ℝ) volume := (sm_cont α).integrable_of_hasCompactSupport hα
  have hzi : ∀ ν : Fin 3, Integrable (fun z : E3 => (α : E3 → ℝ) z * z ν) volume := fun ν =>
    ((sm_cont α).mul (continuous_apply ν)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hα)
  have hz0 : ∀ ν : Fin 3, ∫ z : E3, (α : E3 → ℝ) z * z ν = 0 := fun ν => by
    have := integral_neg_eq_self (fun z : E3 => (α : E3 → ℝ) z * z ν) volume
    simp only [he, Pi.neg_apply, mul_neg, integral_neg] at this
    linarith
  set G : E3 → ℝ := fun z => (α : E3 → ℝ) z * ((f : E3 → ℝ) (x - z) - (f : E3 → ℝ) x + ∑ ν, z ν * (pd ν f : E3 → ℝ) x) with hG
  have e1 : ∫ z, G z = (cvl α f : E3 → ℝ) x - (f : E3 → ℝ) x := by
    have a1 : ∀ z, G z = (α : E3 → ℝ) z * (f : E3 → ℝ) (x - z) - (α : E3 → ℝ) z * (f : E3 → ℝ) x +
        ∑ ν, (α : E3 → ℝ) z * z ν * (pd ν f : E3 → ℝ) x := fun z => by
      simp only [hG, mul_add, mul_sub, Finset.mul_sum, mul_assoc]
    simp only [a1]
    have i1 := cvl_int (h := f) hα x
    have i2 := hαi.mul_const ((f : E3 → ℝ) x)
    have i3 : ∀ ν ∈ Finset.univ, Integrable (fun z : E3 => (α : E3 → ℝ) z * z ν * (pd ν f : E3 → ℝ) x) volume := fun ν _ => (hzi ν).mul_const _
    have b1 := integral_add (i1.sub i2) (integrable_finsetSum _ i3)
    have b2 := integral_sub i1 i2
    have b3 : ∫ z : E3, ∑ ν, (α : E3 → ℝ) z * z ν * (pd ν f : E3 → ℝ) x = 0 := by
      rw [integral_finsetSum _ i3]
      simp only [integral_mul_const, hz0, zero_mul, Finset.sum_const_zero]
    rw [b3, add_zero] at b1
    refine b1.trans (b2.trans ?_)
    rw [integral_mul_const, h1, one_mul, ← cvl_apply hα]
  rw [← e1]
  refine (norm_integral_le_integral_norm G).trans ?_
  have hb : ∀ z, ‖G z‖ ≤ |(α : E3 → ℝ) z| * (9 * r ^ 2 * M) := fun z => by
    rw [hG]; simp only [norm_mul, Real.norm_eq_abs]
    by_cases hz : r < ‖z‖
    · rw [hs z hz]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h2 := tay f hM x (-z)
      rw [norm_neg] at h2
      have e2 : (f : E3 → ℝ) (x + -z) - (f : E3 → ℝ) x - ∑ ν, (-z) ν * (pd ν f : E3 → ℝ) x =
          (f : E3 → ℝ) (x - z) - (f : E3 → ℝ) x + ∑ ν, z ν * (pd ν f : E3 → ℝ) x := by
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [e2] at h2
      refine h2.trans ?_
      push Not at hz
      have := pow_le_pow_left₀ (norm_nonneg z) hz 2
      nlinarith
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (hαi.abs.mul_const _) (ae_of_all _ hb)).trans ?_
  rw [integral_mul_const]
  calc CD.n1 α * (9 * r ^ 2 * M) ≤ κ * (9 * r ^ 2 * M) := mul_le_mul_of_nonneg_right hκ (by positivity)
    _ = _ := by ring

namespace CD

variable (D : CD) {L : ℕ}

/-- `τ` 的范围 `(L^j, 2 L^j]`。 -/
def T2 (L j : ℕ) : Set ℝ := Ioc ((L : ℝ) ^ j) (2 * (L : ℝ) ^ j)

lemma T2_meas (j : ℕ) : MeasurableSet (T2 L j) := measurableSet_Ioc

lemma T2_sub (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : T2 L j ⊆ Tl L j := fun τ h => by
  unfold Tl; rw [if_neg (by omega)]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  refine ⟨h.1, h.2.trans ?_⟩
  rw [pow_succ]; nlinarith

lemma T2_pos (hL : 0 < L) {j : ℕ} {τ : ℝ} (h : τ ∈ T2 L j) : 0 < τ := lt_trans (by positivity) h.1

/-- `∫_{T2} τ^{1-Δ}`。 -/
noncomputable def mT (L j : ℕ) : ℝ := ∫ τ in T2 L j, τ ^ (1 - D.Δ)

/-- `∫ 𝗀`。 -/
noncomputable def ig : ℝ := ∫ x : E3, (D.g : E3 → ℝ) x

/-- `β_j`。 -/
noncomputable def bet (L j : ℕ) : ℝ := (D.mT L j * D.ig)⁻¹

lemma pw_int {a b s : ℝ} (ha : 0 < a) : IntegrableOn (fun τ : ℝ => τ ^ s) (Ioc a b) := by
  rcases le_or_gt a b with h | h
  · refine (ContinuousOn.integrableOn_Icc fun τ hτ => ?_).mono_set Ioc_subset_Icc_self
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ha.trans_le hτ.1).ne')).continuousWithinAt
  · rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty

lemma mT_ge (hL : 0 < L) (j : ℕ) : ((L : ℝ) ^ j) ^ (2 - D.Δ) / 2 ≤ D.mT L j := by
  set u : ℝ := (L : ℝ) ^ j with hu
  have hu0 : 0 < u := by positivity
  have h1 : ∀ τ ∈ T2 L j, u ^ (1 - D.Δ) / 2 ≤ τ ^ (1 - D.Δ) := fun τ hτ => by
    have h2 : u < τ := hτ.1
    have h3 : τ ≤ 2 * u := hτ.2
    have hp : 0 < u ^ (1 - D.Δ) := Real.rpow_pos_of_pos hu0 _
    rcases le_total D.Δ 1 with h | h
    · have := Real.rpow_le_rpow hu0.le h2.le (by linarith : 0 ≤ 1 - D.Δ); linarith
    · have h4 := Real.rpow_le_rpow_of_nonpos (hu0.trans h2) h3 (by linarith : 1 - D.Δ ≤ 0)
      rw [Real.mul_rpow (by norm_num) hu0.le] at h4
      have h5 : (1 : ℝ) / 2 ≤ 2 ^ (1 - D.Δ) := by
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := D.hΔ'; linarith)
      nlinarith
  have h2 : ∫ _τ in T2 L j, u ^ (1 - D.Δ) / 2 ≤ D.mT L j :=
    setIntegral_mono_on (integrableOn_const (by unfold T2; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (pw_int hu0) (T2_meas j) h1
  refine le_trans (le_of_eq ?_) h2
  rw [setIntegral_const, smul_eq_mul, T2, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by rw [← hu]; linarith), ← hu]
  have : u ^ (2 - D.Δ) = u * u ^ (1 - D.Δ) := by
    conv_rhs => rw [← Real.rpow_one u, ← Real.rpow_mul hu0.le, one_mul, ← Real.rpow_add hu0]
    congr 1; ring
  rw [this]; ring

lemma mT_pos (hL : 0 < L) (j : ℕ) : 0 < D.mT L j := lt_of_lt_of_le (by positivity) (D.mT_ge hL j)

lemma bet_pos (hL : 0 < L) (j : ℕ) : 0 < D.bet L j := inv_pos.2 (mul_pos (D.mT_pos hL j) D.g1)

lemma bet_le (hL : 0 < L) (j : ℕ) : D.bet L j ≤ 2 / D.ig * ((L : ℝ) ^ j) ^ (D.Δ - 2) := by
  have h1 := D.mT_ge hL j
  have hu : (0 : ℝ) < ((L : ℝ) ^ j) ^ (2 - D.Δ) := by positivity
  have hg : 0 < D.ig := D.g1
  have e : ((L : ℝ) ^ j) ^ (D.Δ - 2) = (((L : ℝ) ^ j) ^ (2 - D.Δ))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  rw [e, bet, mul_inv]
  calc (D.mT L j)⁻¹ * (D.ig)⁻¹ ≤ (((L : ℝ) ^ j) ^ (2 - D.Δ) / 2)⁻¹ * (D.ig)⁻¹ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h1) (by positivity)
    _ = _ := by field_simp

/-! ### 核 `α_j` -/

open Classical in
/-- 只有 `τ` 的函数族。 -/
noncomputable def S2 (L j : ℕ) (τ : ℝ) : Sm := if τ ∈ T2 L j then D.S τ else 0

open Classical in
noncomputable def g2 (L j : ℕ) (l : List (Fin 3)) (τ : ℝ) : ℝ := if τ ∈ T2 L j then D.mb L l j τ else 0

lemma pw_S2 (j : ℕ) (l : List (Fin 3)) (τ : ℝ) (x : E3) :
    (pw l (D.S2 L j τ) : E3 → ℝ) x = (T2 L j).indicator (fun τ => (pw l (D.S τ) : E3 → ℝ) x) τ := by
  unfold S2
  by_cases h : τ ∈ T2 L j
  · rw [if_pos h, indicator_of_mem h]
  · rw [if_neg h, indicator_of_notMem h, map_zero]; rfl

lemma dm2 (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : Dm (volume : Measure ℝ) (D.S2 L j) (D.g2 L j) where
  meas l x := by
    simp only [pw_S2]
    refine Measurable.indicator ?_ (T2_meas j)
    have := (D.pw_S_meas l x).comp (measurable_id.prodMk (measurable_const (a := (0 : E3))))
    simpa [Function.comp_def] using this
  dom l := by
    have e : D.g2 L j l = (T2 L j).indicator (D.mb L l j) := by
      funext τ; unfold g2; by_cases h : τ ∈ T2 L j <;> simp [h]
    have hm : Measurable (D.g2 L j l) := by rw [e]; exact (D.mb_meas l _).indicator (T2_meas j)
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    have e2 : (fun τ => D.g2 L j l τ ^ 2) = (T2 L j).indicator fun τ => D.mb L l j τ ^ 2 := by
      funext τ; rw [e]; by_cases h : τ ∈ T2 L j <;> simp [h]
    rw [e2, integrable_indicator_iff (T2_meas j)]
    exact (D.mb_int (by omega) l j).mono_set (T2_sub hL hj)
  bd l τ x := by
    rw [pw_S2]; unfold g2
    by_cases h : τ ∈ T2 L j
    · rw [indicator_of_mem h, if_pos h]; exact D.S_mb (by omega) l (T2_sub hL hj h) x
    · rw [indicator_of_notMem h, if_neg h, abs_zero]

lemma S2_supp (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) (τ : ℝ) {x : E3} (hx : (L : ℝ) ^ j < ‖x‖) : (D.S2 L j τ : E3 → ℝ) x = 0 := by
  have h1 := D.pw_S2 (L := L) j [] τ x
  rw [pw_nil] at h1; rw [h1]
  by_cases h : τ ∈ T2 L j
  · rw [indicator_of_mem h]
    refine D.S_supp (T2_pos (by omega) h) ?_ []
    have h2 : τ ≤ 2 * (L : ℝ) ^ j := h.2
    have h3 : (2 : ℝ) ≤ (L : ℝ) ^ j := by
      calc (2 : ℝ) ≤ L := by exact_mod_cast hL
        _ ≤ (L : ℝ) ^ j := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
    linarith
  · rw [indicator_of_notMem h]

/-- `α_j` 的核。 -/
noncomputable def ker2 (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : Kr (Lp ℝ 2 (volume : Measure ℝ)) :=
  (D.dm2 hL hj).ker (R := Metric.closedBall (0 : E3) ((L : ℝ) ^ j)) (isCompact_closedBall _ _) fun τ x hx =>
    D.S2_supp hL hj τ (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)

lemma b2_mem (j : ℕ) : MemLp ((T2 L j).indicator fun _ => D.bet L j) 2 (volume : Measure ℝ) :=
  memLp_indicator_const 2 (T2_meas j) _ (Or.inr (by unfold T2; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

/-- **`α_j`。** -/
noncomputable def al (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : Sm := (D.ker2 hL hj).tst (D.b2_mem (L := L) j).toLp

lemma al_apply (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) (x : E3) :
    (D.al hL hj : E3 → ℝ) x = D.bet L j * ∫ τ in T2 L j, (D.S τ : E3 → ℝ) x := by
  rw [al, Kr.tst_apply, L2.inner_def, ← integral_const_mul, ← integral_indicator (T2_meas j)]
  refine integral_congr_ae ?_
  have h1 := (D.b2_mem (L := L) j).coeFn_toLp
  have h2 := (D.dm2 hL hj).L_ae [] x
  filter_upwards [h1, h2] with τ a1 a2
  rw [a1, show ((D.ker2 hL hj).k x : ℝ → ℝ) τ = _ from a2, pw_S2]
  by_cases h : τ ∈ T2 L j
  · simp only [indicator_of_mem h]; rw [real_inner_eq_re_inner ℝ]; simp [mul_comm]
  · simp only [indicator_of_notMem h]; simp

lemma al_supp (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) {x : E3} (hx : (L : ℝ) ^ j < ‖x‖) : (D.al hL hj : E3 → ℝ) x = 0 := by
  rw [al_apply]
  have : ∀ τ ∈ T2 L j, (D.S τ : E3 → ℝ) x = 0 := fun τ h => by
    have h1 := D.S2_supp hL hj τ hx
    rwa [S2, if_pos h] at h1
  rw [setIntegral_congr_fun (T2_meas j) this]; simp

lemma al_cpt (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : Cs (D.al hL hj) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) ((L : ℝ) ^ j)) fun x hx => D.al_supp hL hj (by
    rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)

lemma S_even (τ : ℝ) (x : E3) : (D.S τ : E3 → ℝ) (-x) = (D.S τ : E3 → ℝ) x := by
  have h1 := D.pw_S [] τ
  simp only [pw_nil] at h1
  rw [h1, h1, ← integral_neg_eq_self]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (D.ρ : E3 → ℝ) (-z) * (D.g : E3 → ℝ) (τ⁻¹ • (-x - -z)) = _
  rw [D.ρe, show τ⁻¹ • (-x - -z) = -(τ⁻¹ • (x - z)) by rw [← smul_neg]; congr 1; abel, D.ge]

lemma al_even (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) (x : E3) : (D.al hL hj : E3 → ℝ) (-x) = (D.al hL hj : E3 → ℝ) x := by
  rw [al_apply, al_apply]; simp only [S_even]

/-! ### 积分 -/

lemma S_joint : Measurable fun q : ℝ × E3 => (D.S q.1 : E3 → ℝ) q.2 := by
  have h := D.pw_S_meas [] 0
  have := h.comp (measurable_fst.prodMk measurable_snd.neg : Measurable fun q : ℝ × E3 => (q.1, -q.2))
  simpa [Function.comp_def] using this

lemma int_ρ : Integrable (D.ρ : E3 → ℝ) volume := (sm_cont _).integrable_of_hasCompactSupport D.ρc
lemma int_gt {τ : ℝ} (hτ : 0 < τ) : Integrable (D.gt τ : E3 → ℝ) volume := (sm_cont _).integrable_of_hasCompactSupport (D.gt_cpt hτ)

lemma gt_nonneg (τ : ℝ) (x : E3) : 0 ≤ (D.gt τ : E3 → ℝ) x := by
  show 0 ≤ 1 * (D.g : E3 → ℝ) (τ⁻¹ • x); rw [one_mul]; exact D.g0 _

lemma n1_g : n1 D.g = D.ig := integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (D.g0 x))

lemma int_gt' {τ : ℝ} (hτ : 0 < τ) : ∫ x : E3, (D.gt τ : E3 → ℝ) x = τ ^ 3 * D.ig := by
  rw [← n1_g, ← D.n1_gt hτ]
  exact integral_congr_ae (ae_of_all _ fun x => (abs_of_nonneg (D.gt_nonneg τ x)).symm)

lemma S_one {τ : ℝ} (hτ : 0 < τ) : ∫ x : E3, (D.S τ : E3 → ℝ) x = τ ^ (1 - D.Δ) * D.ig := by
  have h1 : ∀ x, (D.S τ : E3 → ℝ) x = τ ^ (-D.Δ - 2) * (cvl D.ρ (D.gt τ) : E3 → ℝ) x := fun _ => rfl
  simp only [h1]
  rw [integral_const_mul]
  have h2 : ∫ x : E3, (cvl D.ρ (D.gt τ) : E3 → ℝ) x = 1 * (τ ^ 3 * D.ig) := by
    have := integral_convolution (μ := (volume : Measure E3)) (ν := volume) (ContinuousLinearMap.mul ℝ ℝ) D.int_ρ (D.int_gt hτ)
    rw [D.ρ1, D.int_gt' hτ] at this
    rw [← show (ContinuousLinearMap.mul ℝ ℝ) 1 (τ ^ 3 * D.ig) = 1 * (τ ^ 3 * D.ig) from rfl, ← this]
    exact integral_congr_ae (ae_of_all _ fun x => by rw [cvl_apply D.ρc]; rfl)
  rw [h2]
  have h3 : τ ^ (1 - D.Δ) = τ ^ (-D.Δ - 2) * τ ^ 3 := by
    rw [← Real.rpow_natCast τ 3, ← Real.rpow_add hτ]; congr 1; push_cast; ring
  rw [h3]; ring

lemma n1_cvl {ρ h : Sm} (hρ : Cs ρ) (hh : Cs h) : n1 (cvl ρ h) ≤ n1 ρ * n1 h := by
  have i1 : Integrable (fun x => |(ρ : E3 → ℝ) x|) volume := ((sm_cont ρ).integrable_of_hasCompactSupport hρ).abs
  have i2 : Integrable (fun x => |(h : E3 → ℝ) x|) volume := ((sm_cont h).integrable_of_hasCompactSupport hh).abs
  have h1 := integral_convolution (μ := (volume : Measure E3)) (ν := volume) (ContinuousLinearMap.mul ℝ ℝ) i1 i2
  have h2 := i1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) i2
  refine le_trans ?_ (le_of_eq h1)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) h2 (ae_of_all _ fun x => ?_)
  show |(cvl ρ h : E3 → ℝ) x| ≤ ∫ z, |(ρ : E3 → ℝ) z| * |(h : E3 → ℝ) (x - z)|
  rw [cvl_apply hρ]
  refine (norm_integral_le_integral_norm (fun z => (ρ : E3 → ℝ) z * (h : E3 → ℝ) (x - z))).trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun z => abs_mul _ _)

lemma S_cpt {τ : ℝ} (hτ : 0 < τ) : Cs (D.S τ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) (τ / 4 + 1 / 16)) fun x hx => D.S_supp hτ (by
    rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx) []

lemma S_n1 {τ : ℝ} (hτ : 0 < τ) : n1 (D.S τ) ≤ n1 D.ρ * D.ig * τ ^ (1 - D.Δ) := by
  have h1 : n1 (D.S τ) = τ ^ (-D.Δ - 2) * n1 (cvl D.ρ (D.gt τ)) := by
    unfold n1; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show |τ ^ (-D.Δ - 2) * (cvl D.ρ (D.gt τ) : E3 → ℝ) x| = _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  have h3 : τ ^ (1 - D.Δ) = τ ^ (-D.Δ - 2) * τ ^ 3 := by
    rw [← Real.rpow_natCast τ 3, ← Real.rpow_add hτ]; congr 1; push_cast; ring
  rw [h1, h3]
  refine (mul_le_mul_of_nonneg_left (n1_cvl D.ρc (D.gt_cpt hτ)) (Real.rpow_pos_of_pos hτ _).le).trans (le_of_eq ?_)
  rw [D.n1_gt hτ, n1_g]; ring

/-- `(τ, x) ↦ S τ (x)` 在 `T2 × ℝ³` 上可积。 -/
lemma S_int (hL : 2 ≤ L) (j : ℕ) : Integrable (fun q : ℝ × E3 => (D.S q.1 : E3 → ℝ) q.2) ((volume.restrict (T2 L j)).prod volume) := by
  rw [integrable_prod_iff D.S_joint.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (T2_meas j)] with τ hτ
    exact (sm_cont _).integrable_of_hasCompactSupport (D.S_cpt (T2_pos (by omega) hτ))
  · refine Integrable.mono' (g := fun τ => n1 D.ρ * D.ig * τ ^ (1 - D.Δ)) ((pw_int (by have : 0 < L := by omega
                                                                                       positivity)).const_mul _) ?_ ?_
    · exact D.S_joint.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (T2_meas j)] with τ hτ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact D.S_n1 (T2_pos (by omega) hτ)

lemma bet_mul (hL : 0 < L) (j : ℕ) : D.bet L j * (D.mT L j * D.ig) = 1 :=
  inv_mul_cancel₀ (mul_pos (D.mT_pos hL j) D.g1).ne'

/-- `∫ α_j = 1`。 -/
theorem al_one (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : ∫ x : E3, (D.al hL hj : E3 → ℝ) x = 1 := by
  simp only [al_apply]
  rw [integral_const_mul]
  have h1 := integral_integral_swap (f := fun (τ : ℝ) (x : E3) => (D.S τ : E3 → ℝ) x) (D.S_int hL j)
  rw [← h1, setIntegral_congr_fun (g := fun τ => τ ^ (1 - D.Δ) * D.ig) (T2_meas j) fun τ hτ => D.S_one (T2_pos (by omega) hτ),
    integral_mul_const]
  exact D.bet_mul (by omega) j

/-- `∫ |α_j| ≤ ∫ |ρ|`。 -/
theorem al_n1 (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : n1 (D.al hL hj) ≤ n1 D.ρ := by
  have hb := D.bet_pos (L := L) (by omega) j
  have hS := (D.S_int hL j).norm
  have h0 : ∀ x : E3, |(D.al hL hj : E3 → ℝ) x| ≤ D.bet L j * ∫ τ in T2 L j, ‖(D.S τ : E3 → ℝ) x‖ := fun x => by
    rw [al_apply, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm fun τ => (D.S τ : E3 → ℝ) x) hb.le
  have h2 := hS.integral_prod_right
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h2.const_mul _) (ae_of_all _ h0)).trans ?_
  rw [integral_const_mul]
  have h1 := integral_integral_swap (f := fun (τ : ℝ) (x : E3) => ‖(D.S τ : E3 → ℝ) x‖) hS
  rw [← h1]
  have h3 : ∫ τ in T2 L j, ∫ x : E3, ‖(D.S τ : E3 → ℝ) x‖ ≤ ∫ τ in T2 L j, n1 D.ρ * D.ig * τ ^ (1 - D.Δ) :=
    setIntegral_mono_on hS.integral_prod_left ((pw_int (by have : 0 < L := by omega
                                                           positivity)).const_mul _) (T2_meas j) fun τ hτ => D.S_n1 (T2_pos (by omega) hτ)
  refine (mul_le_mul_of_nonneg_left h3 hb.le).trans (le_of_eq ?_)
  rw [integral_const_mul]
  have h4 := D.bet_mul (L := L) (by omega) j
  calc D.bet L j * (n1 D.ρ * D.ig * ∫ τ in T2 L j, τ ^ (1 - D.Δ)) = n1 D.ρ * (D.bet L j * (D.mT L j * D.ig)) := by unfold mT; ring
    _ = _ := by rw [h4, mul_one]

/-! ### 用胞腔的噪声表示 -/

open Classical in
/-- 胞腔上的函数 `β_j 1_{T2 × Q_c} f(y)`。 -/
noncomputable def vf (L : ℕ) (c : Blk) (f : E3 → ℝ) (p : ℝ × E3) : ℝ := if p.1 ∈ T2 L c.lev ∧ p.2 ∈ Qh L c then D.bet L c.lev * f p.2 else 0

lemma vf_eq (c : Blk) (f : E3 → ℝ) : D.vf L c f = (T2 L c.lev ×ˢ Qh L c).indicator fun p => D.bet L c.lev * f p.2 := by
  funext p; unfold vf; by_cases h : p.1 ∈ T2 L c.lev ∧ p.2 ∈ Qh L c
  · rw [if_pos h, indicator_of_mem (Set.mem_prod.2 h)]
  · rw [if_neg h, indicator_of_notMem (fun h' => h (Set.mem_prod.1 h'))]

lemma vf_vol (hL : 0 < L) (c : Blk) : volume (T2 L c.lev ×ˢ Qh L c) = ENNReal.ofReal (((L : ℝ) ^ c.lev) ^ 4) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Qh_vol hL, T2, Real.volume_Ioc, ← ENNReal.ofReal_mul (by
    have : (0 : ℝ) < (L : ℝ) ^ c.lev := by positivity
    linarith)]
  congr 1; ring

lemma vf_mem (hL : 0 < L) (c : Blk) {f : E3 → ℝ} (hf : Continuous f) : MemLp (D.vf L c f) 2 (volume : Measure (ℝ × E3)) := by
  have hm : MeasurableSet (T2 L c.lev ×ˢ Qh L c) := (T2_meas _).prod (Qh_meas _)
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun k : Fin 3 => isCompact_Icc (a := (L : ℝ) ^ c.lev * (c.pos k - 1 / 2)) (b := (L : ℝ) ^ c.lev * (c.pos k + 1 / 2))).exists_bound_of_continuousOn
    hf.continuousOn
  rw [vf_eq]
  have h1 : MemLp ((T2 L c.lev ×ˢ Qh L c).indicator fun _ => |D.bet L c.lev| * B) 2 (volume : Measure (ℝ × E3)) :=
    memLp_indicator_const 2 hm _ (Or.inr (by rw [vf_vol hL]; exact ENNReal.ofReal_ne_top))
  refine h1.mono (((hf.measurable.comp measurable_snd).const_mul _).indicator hm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  by_cases h : p ∈ T2 L c.lev ×ˢ Qh L c
  · rw [indicator_of_mem h, indicator_of_mem h, norm_mul]
    refine le_trans ?_ (le_abs_self _)
    exact mul_le_mul_of_nonneg_left (hB p.2 fun k hk => Ico_subset_Icc_self ((Set.mem_prod.1 h).2 k hk)) (abs_nonneg _)
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- 向量。 -/
noncomputable def vec (hL : 0 < L) (c : Blk) (f : Sm) : HW := (D.vf_mem hL c (sm_cont f)).toLp

/-- 向量的范数。 -/
theorem vec_norm (hL : 0 < L) (c : Blk) (f : Sm) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y ∈ Qh L c, |(f : E3 → ℝ) y| ≤ B) :
    ‖D.vec hL c f‖ ≤ 2 / D.ig * ((L : ℝ) ^ c.lev) ^ D.Δ * B := by
  have hm : MeasurableSet (T2 L c.lev ×ˢ Qh L c) := (T2_meas _).prod (Qh_meas _)
  set u : ℝ := (L : ℝ) ^ c.lev with hu
  have hu0 : 0 < u := by positivity
  have hb := D.bet_pos hL c.lev
  have hvt : volume (T2 L c.lev ×ˢ Qh L c) ≠ ⊤ := by rw [vf_vol hL]; exact ENNReal.ofReal_ne_top
  have h1 : ‖D.vec hL c f‖ ≤ ‖indicatorConstLp 2 hm hvt (D.bet L c.lev * B)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(D.vf_mem hL c (sm_cont f)).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hm) (hμs := hvt) (c := D.bet L c.lev * B)] with p a1 a2
    rw [vec, a1, a2, vf_eq]
    by_cases h : p ∈ T2 L c.lev ×ˢ Qh L c
    · rw [indicator_of_mem h, indicator_of_mem h, norm_mul, norm_mul, Real.norm_of_nonneg hB0]
      exact mul_le_mul_of_nonneg_left (hB _ (Set.mem_prod.1 h).2) (norm_nonneg _)
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  refine h1.trans ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real, vf_vol hL, ENNReal.toReal_ofReal (by positivity), ← hu,
    Real.norm_of_nonneg (by positivity)]
  have h2 : (u ^ 4) ^ (1 / (2 : ℝ≥0∞).toReal) = u ^ 2 := by
    rw [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h2]
  have h3 := D.bet_le hL c.lev
  rw [← hu] at h3
  have h4 : u ^ (D.Δ - 2) * u ^ 2 = u ^ D.Δ := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0]; congr 1; push_cast; ring
  calc D.bet L c.lev * B * u ^ 2 ≤ 2 / D.ig * u ^ (D.Δ - 2) * B * u ^ 2 := by gcongr
    _ = 2 / D.ig * (u ^ (D.Δ - 2) * u ^ 2) * B := by ring
    _ = _ := by rw [h4]

/-- 内积。 -/
lemma vec_inner (hL : 2 ≤ L) (c : Blk) (hc : 1 ≤ c.lev) (f : Sm) (x : E3) :
    ⟪D.vec (by omega : 0 < L) c f, (D.ker (by omega : 0 < L) c).k x⟫ =
      D.bet L c.lev * ∫ p in T2 L c.lev ×ˢ Qh L c, (f : E3 → ℝ) p.2 * (D.S p.1 : E3 → ℝ) (x - p.2) := by
  have hL0 : 0 < L := by omega
  have hm : MeasurableSet (T2 L c.lev ×ˢ Qh L c) := (T2_meas _).prod (Qh_meas _)
  rw [L2.inner_def, ← integral_const_mul, ← integral_indicator hm]
  refine integral_congr_ae ?_
  filter_upwards [(D.vf_mem hL0 c (sm_cont f)).coeFn_toLp, (D.dm hL0 c).L_ae [] x] with p a1 a2
  rw [vec, a1, show ((D.ker hL0 c).k x : ℝ × E3 → ℝ) p = _ from a2, pw_Sc, vf_eq]
  by_cases h : p ∈ T2 L c.lev ×ˢ Qh L c
  · have h' : p ∈ cel L c := ⟨T2_sub hL hc (Set.mem_prod.1 h).1, (Set.mem_prod.1 h).2⟩
    simp only [indicator_of_mem h, indicator_of_mem h']
    rw [real_inner_eq_re_inner ℝ]; simp [mul_comm]; ring
  · simp only [indicator_of_notMem h]; simp

/-- 半开方体铺满空间，互不相交。 -/
lemma Qh_disj {c c' : Blk} (hl : c.lev = c'.lev) (hL : 0 < L) (hne : c ≠ c') : Disjoint (Qh L c) (Qh L c') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  refine hne ?_
  obtain ⟨i, a⟩ := c; obtain ⟨i', a'⟩ := c'
  obtain rfl : i = i' := hl
  congr 1; funext k
  obtain ⟨h1, h2⟩ := hy k (mem_univ k)
  obtain ⟨h3, h4⟩ := hy' k (mem_univ k)
  have hq : (0 : ℝ) < (L : ℝ) ^ i := by positivity
  simp only at h1 h2 h3 h4
  have h5 : (a k : ℝ) - 1 / 2 < a' k + 1 / 2 := lt_of_mul_lt_mul_left (h1.trans_lt h4) hq.le
  have h6 : (a' k : ℝ) - 1 / 2 < a k + 1 / 2 := lt_of_mul_lt_mul_left (h3.trans_lt h2) hq.le
  have h7 : (a k : ℝ) < ((a' k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h8 : (a' k : ℝ) < ((a k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h9 : a k < a' k + 1 := by exact_mod_cast h7
  have h10 : a' k < a k + 1 := by exact_mod_cast h8
  omega

/-- 含 `y` 的胞腔。 -/
noncomputable def cof (L j : ℕ) (y : E3) : Blk := ⟨j, fun k => ⌊y k / (L : ℝ) ^ j + 1 / 2⌋⟩

lemma cof_mem (hL : 0 < L) (j : ℕ) (y : E3) : y ∈ Qh L (cof L j y) := fun k _ => by
  have hq : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have h1 := Int.floor_le (y k / (L : ℝ) ^ j + 1 / 2)
  have h2 := Int.lt_floor_add_one (y k / (L : ℝ) ^ j + 1 / 2)
  have e : (L : ℝ) ^ j * (y k / (L : ℝ) ^ j) = y k := by field_simp
  simp only [cof]
  constructor
  · calc _ ≤ (L : ℝ) ^ j * (y k / (L : ℝ) ^ j) := mul_le_mul_of_nonneg_left (by linarith) hq.le
      _ = _ := e
  · calc y k = (L : ℝ) ^ j * (y k / (L : ℝ) ^ j) := e.symm
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hq

/-- **引理 15.8 的代数部分**：逐个胞腔的向量之和给出 `α_j * f`。 -/
theorem rep (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) {f : Sm} (hf : Cs f) (T : Finset Blk) (hT : ∀ c ∈ T, c.lev = j)
    (hc : ∀ y, (f : E3 → ℝ) y ≠ 0 → cof L j y ∈ T) (x : E3) :
    ∑ c ∈ T, ⟪D.vec (by omega : 0 < L) c f, (D.ker (by omega : 0 < L) c).k x⟫ = (cvl (D.al hL hj) f : E3 → ℝ) x := by
  have hL0 : 0 < L := by omega
  set F : ℝ × E3 → ℝ := fun p => (f : E3 → ℝ) p.2 * (D.S p.1 : E3 → ℝ) (x - p.2) with hF
  -- 可积
  have hFi : Integrable F ((volume.restrict (T2 L j)).prod volume) := by
    obtain ⟨B, _, hB⟩ := ex_sup hf
    have h1 : Integrable (fun q : ℝ × E3 => (D.S q.1 : E3 → ℝ) (x - q.2)) ((volume.restrict (T2 L j)).prod volume) := by
      have mp : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun y : E3 => x - y) ((volume.restrict (T2 L j)).prod volume) ((volume.restrict (T2 L j)).prod volume) :=
        (MeasurePreserving.id _).prod ((volume : Measure E3).measurePreserving_sub_left x)
      exact mp.integrable_comp_of_integrable (D.S_int hL j)
    exact h1.bdd_mul (c := B) ((sm_cont f).measurable.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hB _)
  have e1 : ∀ c ∈ T, ⟪D.vec hL0 c f, (D.ker hL0 c).k x⟫ = D.bet L j * ∫ p in univ ×ˢ Qh L c, F p ∂((volume.restrict (T2 L j)).prod volume) := fun c h => by
    rw [D.vec_inner hL c (by rw [hT c h]; exact hj) f x, hT c h]
    congr 1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← integral_biUnion_finset T (fun c _ => MeasurableSet.univ.prod (Qh_meas c))
    (fun c hc c' hc' hne => Set.disjoint_prod.2 (Or.inr (Qh_disj ((hT c hc).trans (hT c' hc').symm) hL0 hne))) fun c _ => hFi.integrableOn]
  have e2 : ∫ p in ⋃ c ∈ T, univ ×ˢ Qh L c, F p ∂((volume.restrict (T2 L j)).prod volume) = ∫ p, F p ∂((volume.restrict (T2 L j)).prod volume) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    by_cases h : (f : E3 → ℝ) p.2 = 0
    · simp only [hF, h, zero_mul]
    · exact absurd (mem_iUnion₂.2 ⟨cof L j p.2, hc _ h, Set.mem_prod.2 ⟨mem_univ _, cof_mem hL0 j p.2⟩⟩) hp
  rw [e2, integral_prod_symm _ hFi, cvl_apply' (D.al_cpt hL hj), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show D.bet L j * ∫ τ in T2 L j, (f : E3 → ℝ) y * (D.S τ : E3 → ℝ) (x - y) = (D.al hL hj : E3 → ℝ) (x - y) * (f : E3 → ℝ) y
  rw [integral_const_mul, al_apply]; ring

end CD

end FC

end Flow

end ConformalPhi4
