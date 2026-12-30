/-
被函数 `g` 磨光的向量 `F_g = ∫ g(x) k_x dx`：`L²` 界、与 `k_{l,x}` 的内积、`‖F_g‖²` 的界。
-/
import ConformalPhi4.NoiseVec

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal

section gen

variable {X P : Type*} [MeasurableSpace X] [MeasurableSpace P] {μ : Measure X} {ν : Measure P} [SFinite μ] [SFinite ν]

/-- Cauchy–Schwarz 不等式，带权。 -/
lemma cs_wt {w f : X → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) : (∫⁻ x, w x * f x ∂μ) ^ 2 ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, w x * f x ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun x => w x ^ (1 / 2 : ℝ)) (g := fun x => w x ^ (1 / 2 : ℝ) * f x)
    (hw.pow_const _).aemeasurable ((hw.pow_const _).mul hf).aemeasurable
  have e0 : ∀ a : ℝ≥0∞, a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e1 : ∀ x, ((fun x => w x ^ (1 / 2 : ℝ)) * fun x => w x ^ (1 / 2 : ℝ) * f x) x = w x * f x := fun x => by
    rw [Pi.mul_apply, ← mul_assoc, e0]
  have e2 : ∀ x, (w x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w x := fun x => by rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (w x ^ (1 / 2 : ℝ) * f x) ^ (2 : ℝ) = w x * f x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]; norm_num
  simp only [e1, e2, e3] at h1
  refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num

variable {Φ : X × P → ℝ} (hΦ : Measurable Φ) {K : ℝ} (hK : 0 ≤ K) (h2 : ∀ x, ∫⁻ p, ENNReal.ofReal (Φ (x, p) ^ 2) ∂ν ≤ ENNReal.ofReal K)
  {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g μ)

include hΦ hK h2 hg hgi

/-- 积分的平方。 -/
theorem sm_sq : ∫⁻ p, ENNReal.ofReal ((∫ x, g x * Φ (x, p) ∂μ) ^ 2) ∂ν ≤ ENNReal.ofReal ((∫ x, |g x| ∂μ) ^ 2 * K) := by
  have hG : ∫⁻ x, ‖g x‖ₑ ∂μ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun x => abs_nonneg _)]
    exact lintegral_congr fun x => Real.enorm_eq_ofReal_abs _
  have h1 : ∀ p, ENNReal.ofReal ((∫ x, g x * Φ (x, p) ∂μ) ^ 2) ≤ (∫⁻ x, ‖g x‖ₑ ∂μ) * ∫⁻ x, ‖g x‖ₑ * ENNReal.ofReal (Φ (x, p) ^ 2) ∂μ := fun p => by
    have e1 : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := fun a => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp only [e1]
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    simp only [enorm_mul]
    exact cs_wt hg.enorm (hΦ.comp (measurable_id.prodMk measurable_const)).enorm
  refine (lintegral_mono h1).trans ?_
  have hm : Measurable fun q : P × X => ‖g q.2‖ₑ * ENNReal.ofReal (Φ (q.2, q.1) ^ 2) :=
    (hg.comp measurable_snd).enorm.mul ((hΦ.comp measurable_swap).pow_const 2).ennreal_ofReal
  rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable]
  have h3 : ∫⁻ x, ∫⁻ p, ‖g x‖ₑ * ENNReal.ofReal (Φ (x, p) ^ 2) ∂ν ∂μ ≤ (∫⁻ x, ‖g x‖ₑ ∂μ) * ENNReal.ofReal K := by
    rw [← lintegral_mul_const _ hg.enorm]
    refine lintegral_mono fun x => ?_
    have hm' : Measurable fun p => ENNReal.ofReal (Φ (x, p) ^ 2) := ((hΦ.comp (measurable_const.prodMk measurable_id : Measurable fun p : P => (x, p))).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ hm']
    exact mul_le_mul_right (h2 x) _
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  have h0 : 0 ≤ ∫ x, |g x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  rw [hG, ← mul_assoc, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 h0)]; congr 1; ring

lemma mem2 {f : P → ℝ} (hf : Measurable f) {C : ℝ} (h : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂ν ≤ ENNReal.ofReal C) : MemLp f 2 ν := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ⟨(hf.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]; exact h.trans_lt ENNReal.ofReal_lt_top⟩

/-- 与 `L²` 函数的内积。 -/
theorem sm_inner {u : P → ℝ} (hu : Measurable u) (hu2 : MemLp u 2 ν) :
    Integrable (fun x => g x * ∫ p, u p * Φ (x, p) ∂ν) μ ∧ ∫ p, u p * ∫ x, g x * Φ (x, p) ∂μ ∂ν = ∫ x, g x * ∫ p, u p * Φ (x, p) ∂ν ∂μ := by
  have hΦx : ∀ x, MemLp (fun p => Φ (x, p)) 2 ν := fun x => by
    have hm : Measurable fun p => Φ (x, p) := hΦ.comp (measurable_const.prodMk measurable_id)
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    exact ⟨(hm.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]; exact (h2 x).trans_lt ENNReal.ofReal_lt_top⟩
  set A : ℝ := (∫ p, u p ^ 2 ∂ν) + K with hA
  have hui := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu2
  have hb : ∀ x, ∫ p, ‖u p * Φ (x, p)‖ ∂ν ≤ A := fun x => by
    have i2 := (memLp_two_iff_integrable_sq (hΦx x).1).1 (hΦx x)
    have h3 : ∫ p, Φ (x, p) ^ 2 ∂ν ≤ K := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) i2.1]
      exact ENNReal.toReal_le_of_le_ofReal hK (h2 x)
    calc ∫ p, ‖u p * Φ (x, p)‖ ∂ν ≤ ∫ p, (u p ^ 2 + Φ (x, p) ^ 2) ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hui.add i2) (ae_of_all _ fun p => by
          show ‖u p * Φ (x, p)‖ ≤ u p ^ 2 + Φ (x, p) ^ 2
          rw [Real.norm_eq_abs, abs_mul]; nlinarith [sq_nonneg (|u p| - |Φ (x, p)|), sq_abs (u p), sq_abs (Φ (x, p)), abs_nonneg (u p), abs_nonneg (Φ (x, p))])
      _ ≤ A := by rw [integral_add hui i2]; linarith
  have hm : Measurable fun q : X × P => g q.1 * (u q.2 * Φ q) := (hg.comp measurable_fst).mul ((hu.comp measurable_snd).mul hΦ)
  have hi : Integrable (fun q : X × P => g q.1 * (u q.2 * Φ q)) (μ.prod ν) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (hu2.integrable_mul (hΦx x)).const_mul (g x), ?_⟩
    refine (hgi.norm.mul_const A).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∀ p, ‖g x * (u p * Φ (x, p))‖ = ‖g x‖ * ‖u p * Φ (x, p)‖ := fun p => norm_mul _ _
    simp only [e]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have e1 : ∀ x, ∫ p, g x * (u p * Φ (x, p)) ∂ν = g x * ∫ p, u p * Φ (x, p) ∂ν := fun x => integral_const_mul _ _
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ e1), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ e1), integral_integral_swap (f := fun x p => g x * (u p * Φ (x, p))) hi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show u p * _ = _
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by show u p * (g x * Φ (x, p)) = g x * (u p * Φ (x, p)); ring)

end gen

namespace CD

variable (D : CD)

/-- `F_g(τ,y) = ∫ g(x) S_τ(x - y) dx`。 -/
noncomputable def Fv (g : E3 → ℝ) (p : ℝ × E3) : ℝ := ∫ x, g x * D.kS [] x p

lemma Fv_meas {g : E3 → ℝ} (hg : Measurable g) : Measurable (D.Fv g) := by
  have h : Measurable fun q : (ℝ × E3) × E3 => g q.2 * D.kS [] q.2 q.1 := (hg.comp measurable_snd).mul ((D.kS_joint []).comp measurable_swap)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma cK_nonneg (l : List (Fin 3)) : 0 ≤ D.cK l := by
  unfold cK; have := D.hΔ'; have : 0 < 3 - 2 * D.Δ := by linarith
  positivity

lemma Fv_mem {g : E3 → ℝ} (hg : Measurable g) (hgi : Integrable g volume) : MemLp (D.Fv g) 2 (volume : Measure (ℝ × E3)) :=
  mem_of_sq (D.Fv_meas hg) (sm_sq (D.kS_joint []) (D.cK_nonneg _) (D.kS_sq []) hg hgi)

/-- 两个核的内积。 -/
theorem kk_inner (l : List (Fin 3)) (x x' : E3) {T : ℝ} (hT : 0 ≤ T) :
    ∫ p, D.kT T l x' p * D.kS [] x p = ∫ τ in Ioi T, (pw l (D.Qt τ) : E3 → ℝ) (x' - x) := by
  have hm := gtT_meas T
  have h1 : MemLp (D.kT T l x') 2 (volume : Measure (ℝ × E3)) := (D.kS_mem l x').indicator hm
  have hi : Integrable (fun p => D.kT T l x' p * D.kS [] x p) (volume : Measure (ℝ × E3)) := h1.integrable_mul (D.kS_mem [] x)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  by_cases hτ : τ ∈ Ioi T
  · have hτ0 : 0 < τ := hT.trans_lt hτ
    rw [indicator_of_mem hτ, Qt, pw_cvl_right (D.S_cpt hτ0), cvl_apply (D.S_cpt hτ0)]
    have e : ∀ y, D.kT T l x' (τ, y) * D.kS [] x (τ, y) = (fun z => (D.S τ : E3 → ℝ) z * (pw l (D.S τ) : E3 → ℝ) (x' - x - z)) (y - x) := fun y => by
      rw [kT, indicator_of_mem (show (τ, y) ∈ {p : ℝ × E3 | T < p.1} from hτ)]
      simp only [kS, if_pos hτ0, pw_nil]
      rw [show x' - x - (y - x) = x' - y by abel, ← neg_sub x y, D.S_even, mul_comm]
    simp only [e]
    exact integral_sub_right_eq_self (fun z => (D.S τ : E3 → ℝ) z * (pw l (D.S τ) : E3 → ℝ) (x' - x - z)) x
  · rw [indicator_of_notMem hτ]
    have e : ∀ y, D.kT T l x' (τ, y) * D.kS [] x (τ, y) = 0 := fun y => by
      rw [kT, indicator_of_notMem (show (τ, y) ∉ {p : ℝ × E3 | T < p.1} from hτ), zero_mul]
    simp [e]

lemma kT_zero (l : List (Fin 3)) (x : E3) : D.kT 0 l x = D.kS l x := by
  funext p; unfold kT
  by_cases h : 0 < p.1
  · exact indicator_of_mem (show p ∈ {p : ℝ × E3 | 0 < p.1} from h) _
  · rw [indicator_of_notMem (show p ∉ {p : ℝ × E3 | 0 < p.1} from h)]; simp [kS, h]

lemma kk0 (x x' : E3) : ∫ p, D.kS [] x' p * D.kS [] x p = D.Cw (x' - x) := by
  rw [← kT_zero, D.kk_inner [] x x' le_rfl]; rfl

lemma Cw_even (v : E3) : D.Cw (-v) = D.Cw v := by
  have h1 := D.kk0 v 0
  have h2 := D.kk0 0 v
  rw [zero_sub] at h1; rw [sub_zero] at h2
  rw [← h1, ← h2]; exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)

/-- `⟨k_x, F_g⟩ = ∫ g(x') C(x' - x) dx'`。 -/
theorem kF_inner {g : E3 → ℝ} (hg : Measurable g) (hgi : Integrable g volume) (x : E3) :
    Integrable (fun x' => g x' * D.Cw (x' - x)) volume ∧ ∫ p, D.kS [] x p * D.Fv g p = ∫ x', g x' * D.Cw (x' - x) := by
  obtain ⟨h1, h2⟩ := sm_inner (D.kS_joint []) (D.cK_nonneg _) (D.kS_sq []) hg hgi (D.kS_meas [] x) (D.kS_mem [] x)
  have e : ∀ x', ∫ p, D.kS [] x p * D.kS [] x' p = D.Cw (x' - x) := fun x' => by
    rw [← D.kk0]; exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  simp only [e] at h1 h2
  exact ⟨h1, h2⟩

/-- **零平移**：`X₁ = ∂^α B(x₀) - φ(f)` 的向量与一切 `k_x` 正交。 -/
theorem v1_orth (hrad : Rad (D.g : E3 → ℝ)) (α : List (Fin 3)) {T : ℝ} (hT : 0 < T) (x₀ x : E3) :
    ∫ p, D.kS [] x p * (D.kT T α x₀ p - D.Fv (fun z => (pw α (D.NT T) : E3 → ℝ) (x₀ - z)) p) = 0 := by
  obtain ⟨C, hC, hb⟩ := D.NT_dec' hrad α hT
  have hN : Integrable (pw α (D.NT T) : E3 → ℝ) volume := by
    refine ((integrable_one_add_norm (E := E3) (μ := volume) (r := 6 - 2 * D.Δ) (by rw [fr3]; have := D.b3; push_cast; linarith)).const_mul C).mono' (sm_cont _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hb x
  have hgi : Integrable (fun z => (pw α (D.NT T) : E3 → ℝ) (x₀ - z)) volume := hN.comp_sub_left x₀
  have hgm : Measurable fun z : E3 => (pw α (D.NT T) : E3 → ℝ) (x₀ - z) := (sm_cont _).measurable.comp (measurable_const.sub measurable_id)
  obtain ⟨_, h2⟩ := D.kF_inner hgm hgi x
  have m1 : MemLp (D.kT T α x₀) 2 (volume : Measure (ℝ × E3)) := (D.kS_mem α x₀).indicator (gtT_meas T)
  have i1 : Integrable (fun p => D.kS [] x p * D.kT T α x₀ p) volume := (D.kS_mem [] x).integrable_mul m1
  have i2 : Integrable (fun p => D.kS [] x p * D.Fv (fun z => (pw α (D.NT T) : E3 → ℝ) (x₀ - z)) p) volume := (D.kS_mem [] x).integrable_mul (D.Fv_mem hgm hgi)
  have e1 : ∀ p, D.kS [] x p * (D.kT T α x₀ p - D.Fv (fun z => (pw α (D.NT T) : E3 → ℝ) (x₀ - z)) p) =
      D.kS [] x p * D.kT T α x₀ p - D.kS [] x p * D.Fv (fun z => (pw α (D.NT T) : E3 → ℝ) (x₀ - z)) p := fun p => mul_sub _ _ _
  simp only [e1]
  have e2 : ∫ p, D.kS [] x p * D.kT T α x₀ p = ∫ τ in Ioi T, (pw α (D.Qt τ) : E3 → ℝ) (x₀ - x) := by
    rw [← D.kk_inner α x x₀ hT.le]; exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  have e3 : ∫ x', (pw α (D.NT T) : E3 → ℝ) (x₀ - x') * D.Cw (x' - x) = ∫ τ in Ioi T, (pw α (D.Qt τ) : E3 → ℝ) (x₀ - x) := by
    rw [← (D.cov_NT hrad α hT (x₀ - x)).2, ← integral_sub_left_eq_self (fun z => (pw α (D.NT T) : E3 → ℝ) z * D.Cw (x₀ - x - z)) volume x₀]
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    show _ = _ * D.Cw (x₀ - x - (x₀ - x'))
    rw [show x₀ - x - (x₀ - x') = x' - x by abel]
  rw [integral_sub i1 i2, e2, h2, e3, sub_self]

/-! ### `‖F_g‖²` 的界 -/

lemma S_int1 {τ : ℝ} (hτ : 0 < τ) : Integrable (D.S τ : E3 → ℝ) volume := (sm_cont _).integrable_of_hasCompactSupport (D.S_cpt hτ)

/-- `‖S_τ‖₁` 的常数。 -/
noncomputable def cN1 : ℝ := n1 D.ρ * D.ig

lemma cN1_nonneg : 0 ≤ D.cN1 := mul_nonneg (n1_nonneg _) (by rw [← n1_g]; exact n1_nonneg _)

/-- 固定 `τ` 时。 -/
lemma Fv_slice {g : E3 → ℝ} (hg : Measurable g) (hgi : Integrable g volume) {M : ℝ} (hM : ∀ x, |g x| ≤ M) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ y, ENNReal.ofReal (D.Fv g (τ, y) ^ 2) ≤ ENNReal.ofReal (M * (∫ x, |g x|) * D.cN1 ^ 2 * τ ^ (2 - 2 * D.Δ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN := D.S_n1 hτ
  set N := D.cN1 * τ ^ (1 - D.Δ) with hNd
  have hN0 : 0 ≤ N := mul_nonneg D.cN1_nonneg (by positivity)
  have hS := D.S_int1 hτ
  have hG0 : 0 ≤ ∫ x, |g x| := integral_nonneg fun _ => abs_nonneg _
  have e0 : ∀ y, D.Fv g (τ, y) = ∫ x, g x * (D.S τ : E3 → ℝ) (x - y) := fun y => by simp only [Fv, kS, if_pos hτ, pw_nil]
  have k0 : ∀ y : E3, ∫⁻ x, ‖(D.S τ : E3 → ℝ) (x - y)‖ₑ ≤ ENNReal.ofReal N := fun y => by
    rw [lintegral_sub_right_eq_self (fun x : E3 => ‖(D.S τ : E3 → ℝ) x‖ₑ) y]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hN)
    rw [n1, ofReal_integral_eq_lintegral_ofReal hS.abs (ae_of_all _ fun x => abs_nonneg _)]
    exact lintegral_congr fun x => Real.enorm_eq_ofReal_abs _
  have k1 : ∀ x : E3, ∫⁻ y, ‖(D.S τ : E3 → ℝ) (x - y)‖ₑ ≤ ENNReal.ofReal N := fun x => by
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (k0 x)
    rw [← neg_sub y x, D.S_even]
  have hb1 : ∀ y, ‖D.Fv g (τ, y)‖ₑ ≤ ∫⁻ x, ‖g x‖ₑ * ‖(D.S τ : E3 → ℝ) (x - y)‖ₑ := fun y => by
    rw [e0]; refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun x => enorm_mul _ _))
  have hMe : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal M := fun x => by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hM x)
  have hb2 : ∀ y, ‖D.Fv g (τ, y)‖ₑ ≤ ENNReal.ofReal (M * N) := fun y => by
    refine (hb1 y).trans ((lintegral_mono fun x => mul_le_mul_left (hMe x) _).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hM0]
    exact mul_le_mul_right (k0 y) _
  have hSm : Measurable (D.S τ : E3 → ℝ) := (sm_cont _).measurable
  have hb3 : ∫⁻ y, ‖D.Fv g (τ, y)‖ₑ ≤ ENNReal.ofReal ((∫ x, |g x|) * N) := by
    refine (lintegral_mono hb1).trans ?_
    have hm : Measurable fun q : E3 × E3 => ‖g q.2‖ₑ * ‖(D.S τ : E3 → ℝ) (q.2 - q.1)‖ₑ :=
      (hg.comp measurable_snd).enorm.mul (hSm.comp (measurable_snd.sub measurable_fst)).enorm
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have : ∀ x, ∫⁻ y, ‖g x‖ₑ * ‖(D.S τ : E3 → ℝ) (x - y)‖ₑ ≤ ‖g x‖ₑ * ENNReal.ofReal N := fun x => by
      rw [lintegral_const_mul' _ _ enorm_ne_top]; exact mul_le_mul_right (k1 x) _
    refine (lintegral_mono this).trans (le_of_eq ?_)
    rw [lintegral_mul_const _ hg.enorm, ENNReal.ofReal_mul hG0, ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun x => abs_nonneg _)]
    congr 1; exact lintegral_congr fun x => Real.enorm_eq_ofReal_abs _
  have hb4 : ∀ y, ENNReal.ofReal (D.Fv g (τ, y) ^ 2) ≤ ENNReal.ofReal (M * N) * ‖D.Fv g (τ, y)‖ₑ := fun y => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs, sq]; exact mul_le_mul_left (hb2 y) _
  refine (lintegral_mono hb4).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hb3 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg hM0 hN0)]
  congr 1
  have k2 : τ ^ (2 - 2 * D.Δ) = τ ^ (1 - D.Δ) * τ ^ (1 - D.Δ) := by rw [← Real.rpow_add hτ]; congr 1; ring
  rw [hNd, k2]; ring

lemma Fv_high (g : E3 → ℝ) (r : ℝ) (p : ℝ × E3) : ∫ x, g x * D.kT r [] x p = {p : ℝ × E3 | r < p.1}.indicator (D.Fv g) p := by
  by_cases h : p ∈ {p : ℝ × E3 | r < p.1}
  · rw [indicator_of_mem h]; simp only [kT, indicator_of_mem h]; rfl
  · rw [indicator_of_notMem h]; simp only [kT, indicator_of_notMem h, mul_zero, integral_zero]

/-- 常数。 -/
noncomputable def cV : ℝ := D.cN1 ^ 2 / (3 - 2 * D.Δ) + D.cS [] ^ 2

/-- **方差的一般界**，`r ≥ 1` 任意。 -/
theorem Fv_sq {g : E3 → ℝ} (hg : Measurable g) (hgi : Integrable g volume) {M : ℝ} (hM : ∀ x, |g x| ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ p, ENNReal.ofReal (D.Fv g p ^ 2) ≤
      ENNReal.ofReal (D.cV * (r ^ (3 - 2 * D.Δ) * M * (∫ x, |g x|) + r ^ (-(2 * D.Δ)) * (∫ x, |g x|) ^ 2)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hr0 : 0 < r := by linarith
  have hG0 : 0 ≤ ∫ x, |g x| := integral_nonneg fun _ => abs_nonneg _
  set G := ∫ x, |g x| with hG
  have h3 : 0 < 3 - 2 * D.Δ := by linarith [D.hΔ']
  have hm : Measurable fun p => ENNReal.ofReal (D.Fv g p ^ 2) := ((D.Fv_meas hg).pow_const 2).ennreal_ofReal
  have hA := gtT_meas r
  have hhigh : ∫⁻ p in {p : ℝ × E3 | r < p.1}, ENNReal.ofReal (D.Fv g p ^ 2) ≤ ENNReal.ofReal (G ^ 2 * (D.cS [] ^ 2 * r ^ (-(2 * D.Δ)))) := by
    have hj : Measurable fun q : E3 × (ℝ × E3) => D.kT r [] q.1 q.2 := by
      have e : (fun q : E3 × (ℝ × E3) => D.kT r [] q.1 q.2) = {q : E3 × (ℝ × E3) | r < q.2.1}.indicator fun q => D.kS [] q.1 q.2 := by
        funext q; unfold kT
        by_cases h : r < q.2.1
        · rw [indicator_of_mem (show q.2 ∈ {p : ℝ × E3 | r < p.1} from h), indicator_of_mem (show q ∈ {q : E3 × (ℝ × E3) | r < q.2.1} from h)]
        · rw [indicator_of_notMem (show q.2 ∉ {p : ℝ × E3 | r < p.1} from h), indicator_of_notMem (show q ∉ {q : E3 × (ℝ × E3) | r < q.2.1} from h)]
      rw [e]; exact (D.kS_joint []).indicator (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
    have h4 := sm_sq hj (K := D.cS [] ^ 2 * r ^ (-(2 * D.Δ))) (by positivity) (fun x => by
      have := D.kT_sq [] x hr; simpa using this) hg hgi
    refine le_trans (le_of_eq ?_) h4
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun p => ?_
    show _ = ENNReal.ofReal ((∫ x, g x * D.kT r [] x p) ^ 2)
    rw [D.Fv_high]
    by_cases h : p ∈ {p : ℝ × E3 | r < p.1}
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  have hlow : ∫⁻ p in {p : ℝ × E3 | r < p.1}ᶜ, ENNReal.ofReal (D.Fv g p ^ 2) ≤ ENNReal.ofReal (M * G * D.cN1 ^ 2 * (r ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ))) := by
    rw [← lintegral_indicator hA.compl, Measure.volume_eq_prod, lintegral_prod _ (hm.indicator hA.compl).aemeasurable]
    have h1 : ∀ τ, ∫⁻ y, {p : ℝ × E3 | r < p.1}ᶜ.indicator (fun p => ENNReal.ofReal (D.Fv g p ^ 2)) (τ, y) ≤
        (Ioc (0 : ℝ) r).indicator (fun τ => ENNReal.ofReal (M * G * D.cN1 ^ 2 * τ ^ (2 - 2 * D.Δ))) τ := fun τ => by
      by_cases hτ : τ ∈ Ioc (0 : ℝ) r
      · rw [indicator_of_mem hτ]
        refine le_trans (lintegral_mono fun y => indicator_le_self _ _ _) (D.Fv_slice hg hgi hM hτ.1)
      · rw [indicator_of_notMem hτ]
        have e : ∀ y, {p : ℝ × E3 | r < p.1}ᶜ.indicator (fun p => ENNReal.ofReal (D.Fv g p ^ 2)) (τ, y) = 0 := fun y => by
          by_cases h1 : r < τ
          · exact indicator_of_notMem (fun h : (τ, y) ∈ {p : ℝ × E3 | r < p.1}ᶜ => h h1) _
          · rw [indicator_of_mem (show (τ, y) ∈ {p : ℝ × E3 | r < p.1}ᶜ from h1)]
            have h3 : ¬ 0 < τ := fun h3 => hτ ⟨h3, not_lt.1 h1⟩
            simp [Fv, kS, h3]
        simp [e]
    refine (lintegral_mono h1).trans ?_
    have hii : IntegrableOn (fun τ : ℝ => τ ^ (2 - 2 * D.Δ)) (Ioc 0 r) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal (hii.const_mul _)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => by have : 0 < τ := hτ.1; positivity), integral_const_mul,
      ← intervalIntegral.integral_of_le hr0.le, integral_rpow (Or.inl (by linarith))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.zero_rpow (by linarith), show 2 - 2 * D.Δ + 1 = 3 - 2 * D.Δ by ring, sub_zero]
  rw [← lintegral_add_compl _ hA]
  refine (add_le_add hhigh hlow).trans ?_
  have p1 : 0 ≤ r ^ (3 - 2 * D.Δ) := by positivity
  have p2 : 0 ≤ r ^ (-(2 * D.Δ)) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold cV
  have q1 : 0 ≤ D.cS [] ^ 2 * (r ^ (3 - 2 * D.Δ) * M * G) := by positivity
  have q2 : 0 ≤ D.cN1 ^ 2 / (3 - 2 * D.Δ) * (r ^ (-(2 * D.Δ)) * G ^ 2) := by positivity
  have e : M * G * D.cN1 ^ 2 * (r ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ)) = D.cN1 ^ 2 / (3 - 2 * D.Δ) * (r ^ (3 - 2 * D.Δ) * M * G) := by ring
  rw [e]; linarith

end CD

end FC

end Flow

end ConformalPhi4
