/-
引理 15.12：未揭示的噪声对 `g` 的响应 `s = Σ_{c ∉ 𝔈} t_c`，它在终块上的界。
-/
import ConformalPhi4.EnR
import ConformalPhi4.MdlCov
import ConformalPhi4.RieszW
import ConformalPhi4.Tower

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace CD

variable (D : CD)

lemma sm_m (g : Sm) : Measurable (g : E3 → ℝ) := (sm_cont g).measurable

/-- `F_g` 作为 `L²` 的元，`g` 光滑紧支。 -/
noncomputable def Fs {g : Sm} (hg : Cs g) : HW := D.Fw (sm_m g) (sm_i hg)

/-- 胞腔 `c` 对 `g` 的响应。 -/
noncomputable def tc (L : ℕ) {g : Sm} (hg : Cs g) (c : Blk) : Sm := (D.GG L c).K.tst (vA (cel L c) (cel_meas c) (D.Fs hg))

lemma Fk_int {g : Sm} (hg : Cs g) (l : List (Fin 3)) (x : E3) : Integrable (fun p => D.Fv (g : E3 → ℝ) p * D.kS l x p) (volume : Measure (ℝ × E3)) :=
  (D.Fv_mem (sm_m g) (sm_i hg)).integrable_mul (D.kS_mem l x)

/-- 响应的导数。 -/
lemma tc_val {L : ℕ} (hL : 0 < L) {g : Sm} (hg : Cs g) (c : Blk) (l : List (Fin 3)) (x : E3) :
    (pw l (D.tc L hg c) : E3 → ℝ) x = ∫ p in cel L c, D.Fv (g : E3 → ℝ) p * D.kS l x p := by
  rw [tc, Kr.pw_tst, Kr.tst_apply, D.ker_kv hL c l x, vA_inner2, vA_inner]
  refine setIntegral_congr_ae (cel_meas c) ?_
  filter_upwards [(D.Fv_mem (sm_m g) (sm_i hg)).coeFn_toLp, (D.kS_mem l x).coeFn_toLp] with p h1 h2 _
  rw [Fs, Fw, h1, kv, h2]

/-- `τ` 固定时的响应。 -/
lemma slice_val {g : Sm} (hg : Cs g) (l : List (Fin 3)) (x : E3) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y) = (cvl (D.S τ) (cvl (D.S τ) (pw l g)) : E3 → ℝ) x := by
  have h1 : ∀ y, D.Fv (g : E3 → ℝ) (τ, y) = (cvl (D.S τ) g : E3 → ℝ) y := fun y => by
    rw [cvl_apply' (D.S_cpt hτ)]
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    show (g : E3 → ℝ) x' * D.kS [] x' (τ, y) = _
    rw [kS, if_pos hτ]
    show (g : E3 → ℝ) x' * (D.S τ : E3 → ℝ) (x' - y) = _
    rw [mul_comm, ← neg_sub y x', D.S_even]
  have h2 : cvl (D.S τ) (cvl (D.S τ) (pw l g)) = cvl (pw l (D.S τ)) (cvl (D.S τ) g) := by
    rw [← pw_cvl_right (D.S_cpt hτ), ← pw_cvl_right (D.S_cpt hτ), pw_cvl_left (D.S_cpt hτ)]
  rw [h2, cvl_apply' (pw_cpt (D.S_cpt hτ) l)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y) = _
  rw [h1, kS, if_pos hτ, mul_comm]

lemma S_n1' {τ : ℝ} (hτ : 0 < τ) : n1 (D.S τ) ≤ D.cN1 * τ ^ (1 - D.Δ) := D.S_n1 hτ

/-- 两次卷积的界。 -/
lemma slice_bd {f : Sm} {x : E3} {τ B : ℝ} (hτ : 0 < τ) (hB0 : 0 ≤ B) (hB : ∀ y : E3, ‖y - x‖ ≤ τ / 2 + 1 / 8 → |(f : E3 → ℝ) y| ≤ B) :
    |(cvl (D.S τ) (cvl (D.S τ) f) : E3 → ℝ) x| ≤ D.cN1 ^ 2 * τ ^ (2 - 2 * D.Δ) * B := by
  have hN := D.S_n1' hτ
  have h0 : 0 ≤ D.cN1 * τ ^ (1 - D.Δ) := mul_nonneg D.cN1_nonneg (by positivity)
  have hs : ∀ z, (D.S τ : E3 → ℝ) z ≠ 0 → ‖z‖ ≤ τ / 4 + 1 / 16 := fun z hz => by
    by_contra h; exact hz (D.S_supp hτ (not_le.1 h) [])
  have h1 : ∀ z, (D.S τ : E3 → ℝ) z ≠ 0 → |(cvl (D.S τ) f : E3 → ℝ) (x - z)| ≤ n1 (D.S τ) * B := fun z hz =>
    cvl_bd (D.S_cpt hτ) fun w hw => hB _ (by
      have h2 := hs z hz; have h3 := hs w hw
      have h4 : x - z - w - x = -(z + w) := by abel
      rw [h4, norm_neg]
      exact (norm_add_le _ _).trans (by linarith))
  refine (cvl_bd (D.S_cpt hτ) h1).trans ?_
  have hN' : ∫ z, |(D.S τ : E3 → ℝ) z| ≤ D.cN1 * τ ^ (1 - D.Δ) := hN
  have e : τ ^ (2 - 2 * D.Δ) = τ ^ (1 - D.Δ) * τ ^ (1 - D.Δ) := by rw [← Real.rpow_add hτ]; congr 1; ring
  calc _ ≤ (D.cN1 * τ ^ (1 - D.Δ)) * ((D.cN1 * τ ^ (1 - D.Δ)) * B) := mul_le_mul hN' (mul_le_mul_of_nonneg_right hN hB0) (mul_nonneg (n1_nonneg _) hB0) h0
    _ = _ := by rw [e]; ring

/-! ### 整层的响应 -/

/-- `∫_0^{L^j} τ^{2-2Δ} dτ`。 -/
noncomputable def Vj (L j : ℕ) : ℝ := if j = 0 then 0 else ((L : ℝ) ^ j) ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ)

lemma e3 : 0 < 3 - 2 * D.Δ := by have := D.hΔ'; linarith

lemma rp_int (T : ℝ) : IntegrableOn (fun τ : ℝ => τ ^ (2 - 2 * D.Δ)) (Ioc 0 T) := by
  rcases le_or_gt 0 T with h | h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith [D.e3]))
  · rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty

lemma Tl_sub {L : ℕ} (hL : 0 < L) (j : ℕ) : Tl L j ⊆ Ioc 0 ((L : ℝ) ^ (j + 1)) := fun _ h => ⟨Tl_pos hL h, Tl_le hL h⟩

lemma Tl_rp {L : ℕ} (hL : 0 < L) (j : ℕ) : ∫ τ in Tl L j, τ ^ (2 - 2 * D.Δ) = D.Vj L (j + 1) - D.Vj L j := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have he := D.e3
  have hv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ τ in Ioc a b, τ ^ (2 - 2 * D.Δ) = b ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ) - a ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ) := fun a b _ hab => by
    rw [← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl (by linarith))]
    rw [show 2 - 2 * D.Δ + 1 = 3 - 2 * D.Δ by ring, sub_div]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp only [Tl, if_true, Vj, zero_add, pow_one, one_ne_zero, if_false, sub_zero]
    rw [hv 0 L le_rfl (by positivity), Real.zero_rpow he.ne', zero_div, sub_zero]
  · have h1 : j ≠ 0 := by omega
    simp only [Tl, if_neg h1, Vj, Nat.succ_ne_zero, if_false]
    rw [hv _ _ (by positivity) (pow_le_pow_right₀ hL1 (Nat.le_succ j))]

lemma sum_Vj {L : ℕ} (hL : 0 < L) (n : ℕ) : ∑ j ∈ Finset.range n, ∫ τ in Tl L j, τ ^ (2 - 2 * D.Δ) = D.Vj L n := by
  rw [Finset.sum_congr rfl fun j _ => D.Tl_rp hL j, Finset.sum_range_sub (D.Vj L)]
  simp [Vj]

lemma lev_meas (L j : ℕ) : MeasurableSet (Tl L j ×ˢ (univ : Set E3)) := (Tl_meas j).prod MeasurableSet.univ

/-- 整层的响应。 -/
lemma full_bd {L : ℕ} (hL : 0 < L) {g : Sm} (hg : Cs g) (l : List (Fin 3)) (x : E3) (j : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : E3, ‖y - x‖ ≤ (L : ℝ) ^ (j + 1) / 2 + 1 / 8 → |(pw l g : E3 → ℝ) y| ≤ B) :
    |∫ p in Tl L j ×ˢ (univ : Set E3), D.Fv (g : E3 → ℝ) p * D.kS l x p| ≤ D.cN1 ^ 2 * B * ∫ τ in Tl L j, τ ^ (2 - 2 * D.Δ) := by
  have hi := (D.Fk_int hg l x).integrableOn (s := Tl L j ×ˢ (univ : Set E3))
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  simp only [Measure.restrict_univ]
  rw [← integral_const_mul]
  have hi2 : IntegrableOn (fun τ : ℝ => τ ^ (2 - 2 * D.Δ)) (Tl L j) := (D.rp_int _).mono_set (Tl_sub hL j)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi2.const_mul _) ?_
  refine (ae_restrict_iff' (Tl_meas j)).2 (ae_of_all _ fun τ hτ => ?_)
  have h0 := Tl_pos hL hτ
  show ‖∫ y, D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖ ≤ D.cN1 ^ 2 * B * τ ^ (2 - 2 * D.Δ)
  rw [D.slice_val hg l x h0, Real.norm_eq_abs]
  refine (D.slice_bd h0 hB0 fun y hy => hB y (hy.trans ?_)).trans (le_of_eq (by ring))
  have := Tl_le hL hτ; linarith

/-- 部分的层的常数。 -/
noncomputable def cPl (L : ℕ) (l : List (Fin 3)) : ℝ := D.cN1 * D.cS l * (L : ℝ) ^ 5 * (1 + 1 / (3 - 2 * D.Δ))

lemma cPl_nonneg (L : ℕ) (l : List (Fin 3)) : 0 ≤ D.cPl L l := by
  have h1 := D.cN1_nonneg; have h2 := D.cS_nonneg l; have h3 := D.e3
  unfold cPl; positivity

/-- `|F_g(τ, y)|` 的界。 -/
lemma Fv_loc {g : Sm} {τ B : ℝ} {y : E3} (hτ : 0 < τ) (hB : ∀ y' : E3, ‖y' - y‖ ≤ τ / 4 + 1 / 16 → |(g : E3 → ℝ) y'| ≤ B) (hB0 : 0 ≤ B) :
    |D.Fv (g : E3 → ℝ) (τ, y)| ≤ D.cN1 * τ ^ (1 - D.Δ) * B := by
  have h1 : D.Fv (g : E3 → ℝ) (τ, y) = (cvl (D.S τ) g : E3 → ℝ) y := by
    rw [cvl_apply' (D.S_cpt hτ)]
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    show (g : E3 → ℝ) x' * D.kS [] x' (τ, y) = _
    rw [kS, if_pos hτ]
    show (g : E3 → ℝ) x' * (D.S τ : E3 → ℝ) (x' - y) = _
    rw [mul_comm, ← neg_sub y x', D.S_even]
  rw [h1]
  refine (cvl_bd (D.S_cpt hτ) fun z hz => hB _ ?_).trans (mul_le_mul_of_nonneg_right (D.S_n1' hτ) hB0)
  by_contra h
  refine hz (D.S_supp hτ ?_ [])
  rw [show y - z - y = -z by abel, norm_neg] at h; exact not_le.1 h

/-- 层 `j` 的一部分的响应。 -/
lemma part_bd {L : ℕ} (hL : 0 < L) {g : Sm} (hg : Cs g) (l : List (Fin 3)) (x : E3) (j : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : E3, ‖y - x‖ ≤ (L : ℝ) ^ (j + 1) / 2 + 1 / 8 → |(g : E3 → ℝ) y| ≤ B) {U : Set (ℝ × E3)} (hU : MeasurableSet U) (hUs : U ⊆ Tl L j ×ˢ univ) :
    |∫ p in U, D.Fv (g : E3 → ℝ) p * D.kS l x p| ≤ D.cPl L l * ((L : ℝ) ^ j) ^ (3 - 2 * D.Δ - l.length) * B := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have he := D.e3
  have hc1 := D.cN1_nonneg; have hc2 := D.cS_nonneg l
  have hI := (D.Fk_int hg l x).integrableOn (s := Tl L j ×ˢ (univ : Set E3))
  -- 先换成绝对值在整层上的积分
  have h1 : |∫ p in U, D.Fv (g : E3 → ℝ) p * D.kS l x p| ≤ ∫ p in Tl L j ×ˢ (univ : Set E3), ‖D.Fv (g : E3 → ℝ) p * D.kS l x p‖ :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ hUs))
  -- 每个 `τ`
  have h2 : ∀ τ ∈ Tl L j, ∀ s : ℝ, 0 ≤ s → (∀ z : E3, |(pw l (D.S τ) : E3 → ℝ) z| ≤ s) →
      ∫ y, ‖D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖ ≤ D.cN1 * τ ^ (1 - D.Δ) * B * s * (τ / 2 + 1 / 8) ^ 3 := fun τ hτ s hs hsup => by
    have h0 := Tl_pos hL hτ
    have hTle := Tl_le hL hτ
    set r := τ / 4 + 1 / 16 with hr
    have hr0 : 0 < r := by positivity
    have hK : 0 ≤ D.cN1 * τ ^ (1 - D.Δ) * B * s := by positivity
    have h3 : ∀ y, ‖D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖ ≤ (Metric.closedBall x r).indicator (fun _ => D.cN1 * τ ^ (1 - D.Δ) * B * s) y := fun y => by
      rw [kS, if_pos h0]
      by_cases hy : y ∈ Metric.closedBall x r
      · rw [indicator_of_mem hy, norm_mul]
        refine mul_le_mul (D.Fv_loc h0 (fun y' hy' => hB y' ?_) hB0) (hsup _) (norm_nonneg _) (by positivity)
        have h4 := mem_closedBall_iff_norm.1 hy
        have h5 : ‖y' - x‖ ≤ ‖y' - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
      · rw [indicator_of_notMem hy]
        have h4 : (pw l (D.S τ) : E3 → ℝ) (x - y) = 0 := D.S_supp h0 (by
          rw [mem_closedBall_iff_norm, not_le] at hy; rwa [norm_sub_rev] at hy) l
        show ‖_ * (pw l (D.S τ) : E3 → ℝ) (x - y)‖ ≤ 0
        rw [h4, mul_zero, norm_zero]
    have h6 : Integrable ((Metric.closedBall x r).indicator fun _ : E3 => D.cN1 * τ ^ (1 - D.Δ) * B * s) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (by exact (isCompact_closedBall x r).measure_lt_top.ne))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) h6 (ae_of_all _ h3)).trans (le_of_eq ?_)
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_pi_closedBall x hr0.le,
      ENNReal.toReal_ofReal (by positivity), Fintype.card_fin, mul_comm]
    congr 1; rw [hr]; ring
  have hI' : Integrable (fun q : ℝ × E3 => ‖D.Fv (g : E3 → ℝ) q * D.kS l x q‖) ((volume.restrict (Tl L j)).prod (volume.restrict univ)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hI.norm
  have h7 : ∫ p in Tl L j ×ˢ (univ : Set E3), ‖D.Fv (g : E3 → ℝ) p * D.kS l x p‖ = ∫ τ in Tl L j, ∫ y, ‖D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖ := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI.norm)]
    simp only [Measure.restrict_univ]
  have hint : IntegrableOn (fun τ => ∫ y, ‖D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖) (Tl L j) := by
    have := hI'.integral_prod_left; simp only [Measure.restrict_univ] at this; exact this
  refine h1.trans (h7.le.trans ?_)
  have hTm := Tl_meas (L := L) j
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have k1 : ∀ τ ∈ Tl L 0, ∫ y, ‖D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖ ≤ D.cN1 * D.cS l * B * (L : ℝ) ^ 3 * τ ^ (2 - 2 * D.Δ) := fun τ hτ => by
      have h0 := Tl_pos hL hτ
      have hTle := Tl_le hL hτ
      rw [zero_add, pow_one] at hTle
      refine (h2 τ hτ (D.cS l * τ ^ (1 - D.Δ)) (by positivity) (D.S_small l h0)).trans ?_
      have k2 : (τ / 2 + 1 / 8) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      have e : τ ^ (2 - 2 * D.Δ) = τ ^ (1 - D.Δ) * τ ^ (1 - D.Δ) := by rw [← Real.rpow_add h0]; congr 1; ring
      calc _ ≤ D.cN1 * τ ^ (1 - D.Δ) * B * (D.cS l * τ ^ (1 - D.Δ)) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left k2 (by positivity)
        _ = _ := by rw [e]; ring
    have k3 : IntegrableOn (fun τ => D.cN1 * D.cS l * B * (L : ℝ) ^ 3 * τ ^ (2 - 2 * D.Δ)) (Tl L 0) := ((D.rp_int _).mono_set (Tl_sub hL 0)).const_mul _
    refine (setIntegral_mono_on hint k3 hTm k1).trans ?_
    rw [integral_const_mul, D.Tl_rp hL 0]
    simp only [Vj, if_true, zero_add, one_ne_zero, if_false, sub_zero, pow_one, pow_zero, Real.one_rpow, mul_one]
    have k4 : (L : ℝ) ^ (3 - 2 * D.Δ) ≤ (L : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (L : ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith [D.hΔ])
    have k5 : (L : ℝ) ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ) ≤ (L : ℝ) ^ 2 * (1 + 1 / (3 - 2 * D.Δ)) := by
      rw [mul_add, mul_one, mul_one_div]
      have : (L : ℝ) ^ (3 - 2 * D.Δ) / (3 - 2 * D.Δ) ≤ (L : ℝ) ^ 2 / (3 - 2 * D.Δ) := div_le_div_of_nonneg_right k4 he.le
      have h9 : 0 ≤ (L : ℝ) ^ 2 := by positivity
      linarith
    calc _ ≤ D.cN1 * D.cS l * B * (L : ℝ) ^ 3 * ((L : ℝ) ^ 2 * (1 + 1 / (3 - 2 * D.Δ))) := mul_le_mul_of_nonneg_left k5 (by positivity)
      _ = _ := by unfold cPl; ring
  · have hj : j ≠ 0 := by omega
    set u : ℝ := (L : ℝ) ^ j with hu
    have hu1 : 1 ≤ u := one_le_pow₀ hL1
    have hu0 : 0 < u := by linarith
    set e : ℝ := 2 - 2 * D.Δ - l.length with hedef
    have hT : Tl L j = Ioc u (L * u) := by simp only [Tl, if_neg hj]; rw [pow_succ, mul_comm]
    have k1 : ∀ τ ∈ Tl L j, ∫ y, ‖D.Fv (g : E3 → ℝ) (τ, y) * D.kS l x (τ, y)‖ ≤ D.cN1 * D.cS l * B * (L * u ^ e) := fun τ hτ => by
      have h0 := Tl_pos hL hτ
      have hτ' := hτ; rw [hT] at hτ'
      have hτ1 : 1 ≤ τ := hu1.trans hτ'.1.le
      refine (h2 τ hτ (D.cS l * τ ^ (-(D.Δ + 2 + l.length))) (by positivity) (D.S_big l h0)).trans ?_
      have k2 : (τ / 2 + 1 / 8) ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      have k3 : τ ^ (1 - D.Δ) * τ ^ (-(D.Δ + 2 + l.length)) * τ ^ 3 = τ ^ e := by
        rw [← Real.rpow_natCast τ 3, ← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; rw [hedef]; push_cast; ring
      have k4 : τ ^ e ≤ L * u ^ e := by
        have h9 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
        rcases le_or_gt 0 e with h10 | h10
        · calc τ ^ e ≤ (L * u) ^ e := Real.rpow_le_rpow h0.le hτ'.2 h10
            _ = (L : ℝ) ^ e * u ^ e := Real.mul_rpow hL0.le hu0.le
            _ ≤ L * u ^ e := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (L : ℝ) ^ e ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hedef]; linarith [D.hΔ])
                _ = L := Real.rpow_one _
        · calc τ ^ e ≤ u ^ e := Real.rpow_le_rpow_of_nonpos hu0 hτ'.1.le h10.le
            _ ≤ L * u ^ e := le_mul_of_one_le_left (by positivity) hL1
      calc _ ≤ D.cN1 * τ ^ (1 - D.Δ) * B * (D.cS l * τ ^ (-(D.Δ + 2 + l.length))) * τ ^ 3 := mul_le_mul_of_nonneg_left k2 (by positivity)
        _ = D.cN1 * D.cS l * B * (τ ^ (1 - D.Δ) * τ ^ (-(D.Δ + 2 + l.length)) * τ ^ 3) := by ring
        _ ≤ _ := by rw [k3]; exact mul_le_mul_of_nonneg_left k4 (by positivity)
    have hfin : volume (Tl L j) ≠ ⊤ := by rw [hT, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    refine (setIntegral_mono_on hint (integrableOn_const hfin) hTm k1).trans ?_
    rw [setIntegral_const, Measure.real, hT, Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul]
    have k5 : u * u ^ e = u ^ (3 - 2 * D.Δ - l.length) := by
      nth_rewrite 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu0]; congr 1; rw [hedef]; ring
    have k6 : L * u - u ≤ L * u := by linarith
    have k7 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 5 * (1 + 1 / (3 - 2 * D.Δ)) := by
      have h9 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      refine h9.trans (le_mul_of_one_le_right (by positivity) ?_)
      have : 0 ≤ 1 / (3 - 2 * D.Δ) := by positivity
      linarith
    calc _ ≤ L * u * (D.cN1 * D.cS l * B * (L * u ^ e)) := mul_le_mul_of_nonneg_right k6 (by positivity)
      _ = D.cN1 * D.cS l * (u * u ^ e) * B * (L : ℝ) ^ 2 := by ring
      _ ≤ D.cN1 * D.cS l * (u * u ^ e) * B * ((L : ℝ) ^ 5 * (1 + 1 / (3 - 2 * D.Δ))) := mul_le_mul_of_nonneg_left k7 (by positivity)
      _ = _ := by rw [k5]; unfold cPl; ring

end CD

end FC

end Flow

end ConformalPhi4
