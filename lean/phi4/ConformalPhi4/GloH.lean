/-
引理 15.12：`∂^α B(x₀)` 分解为与场正交的部分、近处与远处的检验函数。
-/
import ConformalPhi4.GloG
import ConformalPhi4.Cutoff

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace CD

variable (D : CD) (hrad : Rad (D.g : E3 → ℝ)) (hΔ : 4 * D.Δ ≤ 3)

include hrad hΔ in
/-- 核的各阶导数的一致的界。 -/
lemma NT_all (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ l : List (Fin 3), l.length ≤ n → ∀ T : ℝ, 0 < T → ∀ x : E3,
    |(pw l (D.NT T) : E3 → ℝ) x| ≤ C * T⁻¹ ^ (3 + l.length) * (1 + T⁻¹ * ‖x‖) ^ (-(9 / 2 : ℝ)) := by
  choose c hc h using fun l => D.NT_bd hrad l
  refine ⟨∑ l ∈ wds n, c l + 1, by have := Finset.sum_nonneg fun l (_ : l ∈ wds n) => hc l; linarith, fun l hl T hT x => (h l T hT x).trans ?_⟩
  have h1 : c l ≤ ∑ l ∈ wds n, c l + 1 := (Finset.single_le_sum (fun l _ => hc l) (mem_wds.2 hl)).trans (by linarith)
  have h2 : (1 + T⁻¹ * ‖x‖) ^ (-(6 - 2 * D.Δ)) ≤ (1 + T⁻¹ * ‖x‖) ^ (-(9 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by have : 0 ≤ T⁻¹ * ‖x‖ := by positivity
                                         linarith) (by linarith)
  have h0 := hc l
  have h3 : 0 ≤ T⁻¹ ^ (3 + l.length) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (by positivity) (mul_nonneg (h0.trans h1) h3)

/-- `z ↦ ∂^α 𝒩_T(x₀ - z)`。 -/
noncomputable def fT (α : List (Fin 3)) (T : ℝ) (x₀ : E3) : Sm := shf x₀ (scl 1 (-1) (pw α (D.NT T)))

lemma fT_apply (α : List (Fin 3)) (T : ℝ) (x₀ z : E3) : (D.fT α T x₀ : E3 → ℝ) z = (pw α (D.NT T) : E3 → ℝ) (x₀ - z) := by
  show 1 * (pw α (D.NT T) : E3 → ℝ) ((-1 : ℝ) • (z - x₀)) = _
  rw [one_mul, neg_one_smul, neg_sub]

lemma pw_fT (l α : List (Fin 3)) (T : ℝ) (x₀ z : E3) : |(pw l (D.fT α T x₀) : E3 → ℝ) z| = |(pw (l ++ α) (D.NT T) : E3 → ℝ) (x₀ - z)| := by
  rw [fT, pw_shf, pw_scl, ← pw_append]
  show |1 * (-1) ^ l.length * (pw (l ++ α) (D.NT T) : E3 → ℝ) ((-1 : ℝ) • (z - x₀))| = _
  rw [abs_mul, one_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, neg_one_smul, neg_sub]

/-- `λ = t^{Δ+|α|}`，`T = L t`。 -/
noncomputable def lm (t : ℝ) (α : List (Fin 3)) : ℝ := t ^ (D.Δ + α.length)

lemma lm_pos {t : ℝ} (ht : 0 < t) (α : List (Fin 3)) : 0 < D.lm t α := Real.rpow_pos_of_pos ht _

/-- `q(z) = (1 + |z - x₀|/T)^{-9/2}`。 -/
noncomputable def qT (T : ℝ) (x₀ z : E3) : ℝ := (1 + T⁻¹ * ‖z - x₀‖) ^ (-(9 / 2 : ℝ))

lemma qT_pos {T : ℝ} (hT : 0 < T) (x₀ z : E3) : 0 < qT T x₀ z := Real.rpow_pos_of_pos (by positivity) _

/-- 归一化的核的界。 -/
lemma lm_T {t : ℝ} (ht : 0 < t) {L : ℝ} (hL : 1 ≤ L) (α : List (Fin 3)) : D.lm t α * (L * t)⁻¹ ^ (3 + α.length) ≤ t ^ (D.Δ - 3) := by
  have h1 : (L * t)⁻¹ ^ (3 + α.length) ≤ t⁻¹ ^ (3 + α.length) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact inv_anti₀ ht (le_mul_of_one_le_left ht.le hL)
  refine (mul_le_mul_of_nonneg_left h1 (D.lm_pos ht α).le).trans (le_of_eq ?_)
  have h2 : t⁻¹ ^ (3 + α.length) = t ^ (-(3 + α.length : ℝ)) := by
    rw [inv_pow, Real.rpow_neg ht.le, ← Real.rpow_natCast]; push_cast; rfl
  rw [h2, lm, ← Real.rpow_add ht]; congr 1; ring

/-- 与权 `ϖ` 比较。 -/
lemma qT_vp {t : ℝ} (ht : 0 < t) {L : ℝ} (hL : 1 ≤ L) (x₀ y : E3) : qT (L * t) x₀ y ≤ L ^ 4 * vp t x₀ y := by
  set r := ‖y - x₀‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hL0 : 0 < L := by linarith
  set a := 1 + (L * t)⁻¹ * r with ha
  have ha1 : 1 ≤ a := by have : 0 ≤ (L * t)⁻¹ * r := by positivity
                         linarith
  have h1 : a ^ (-(9 / 2 : ℝ)) ≤ a ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have h2 : a ^ (-(4 : ℝ)) = (a ^ 4)⁻¹ := by rw [Real.rpow_neg (by linarith)]; congr 1; norm_cast
  have h3 : 1 + r / t ≤ L * a := by
    have : L * a = L + r / t := by rw [ha]; field_simp
    rw [this]; linarith
  have h4 : (1 + r / t) ^ 4 ≤ L ^ 4 * a ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 4
  refine h1.trans (h2.trans_le ?_)
  show (a ^ 4)⁻¹ ≤ L ^ 4 * ((1 + r / t) ^ 4)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

include hrad hΔ in
/-- **近处与远处的分解。** 常数只依赖 `D, L, N, n`。 -/
theorem ex_near {L : ℝ} (hL : 1 ≤ L) (N n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ α : List (Fin 3), α.length ≤ n → ∀ t : ℝ, 0 < t → ∀ (x₀ : E3) (d : ℝ), C * t ≤ d → ∃ g h : Sm, Cs g ∧
    (∀ y : E3, D.lm t α * (D.fT α (L * t) x₀ : E3 → ℝ) y = (g : E3 → ℝ) y + (h : E3 → ℝ) y) ∧ (∀ y : E3, d < ‖y - x₀‖ → (g : E3 → ℝ) y = 0) ∧
    (∀ l : List (Fin 3), l.length ≤ N → ∀ y : E3, |(pw l g : E3 → ℝ) y| ≤ C * t ^ (D.Δ - 3) * t⁻¹ ^ l.length * vp t x₀ y) ∧
    (∀ y : E3, |(h : E3 → ℝ) y| ≤ C * t ^ (D.Δ - 3) * qT (L * t) x₀ y) ∧ ∀ y : E3, ‖y - x₀‖ < d / 2 → (h : E3 → ℝ) y = 0 := by
  obtain ⟨C₁, hC₁, h1⟩ := D.NT_all hrad hΔ (N + n)
  obtain ⟨C₂, hC₂, h2⟩ := ex_cut N
  have hL0 : 0 < L := by linarith
  set C := 2 ^ N * C₁ * L ^ 4 + 2 * C₁ + 2 * C₂ with hC
  have p1 : 0 ≤ 2 ^ N * C₁ * L ^ 4 := by positivity
  have hCa : 2 ^ N * C₁ * L ^ 4 ≤ C := by linarith
  have hCb : 2 * C₁ ≤ C := by linarith
  have hCc : 2 * C₂ ≤ C := by linarith
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, hC1, fun α hα t ht x₀ d hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hT : 0 < L * t := by positivity
  obtain ⟨a, b, hab, ha0, ha1, ha2, -, hbB⟩ := h2 x₀ (d / 2) d (by linarith) (by linarith)
  have hb1 : ∀ y : E3, ‖y - x₀‖ ≤ d / 2 → (b : E3 → ℝ) y = 1 := fun y hy => ha0 y (ha2 y hy)
  have hb0 : ∀ y : E3, d < ‖y - x₀‖ → (b : E3 → ℝ) y = 0 := fun y hy => by
    have := hab y; rw [ha1 y hy] at this
    have : (b : E3 → ℝ) y ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hbb : ∀ y : E3, |(b : E3 → ℝ) y| ≤ 1 := fun y => by simpa using hbB [] (Nat.zero_le _) y (mem_univ _)
  have hlam := D.lm_pos ht α
  set lam := D.lm t α with hlamd
  set f := D.fT α (L * t) x₀ with hf
  have hfb : ∀ (l : List (Fin 3)), l.length ≤ N → ∀ y : E3, |(pw l f : E3 → ℝ) y| ≤ (C₁ * (L * t)⁻¹ ^ (3 + α.length) * qT (L * t) x₀ y) * (L * t)⁻¹ ^ l.length := fun l hl y => by
    rw [hf, pw_fT]
    have h3 := h1 (l ++ α) (by rw [List.length_append]; omega) (L * t) hT (x₀ - y)
    rw [norm_sub_rev] at h3
    refine h3.trans (le_of_eq ?_)
    rw [List.length_append, qT, show 3 + (l.length + α.length) = 3 + α.length + l.length by ring, pow_add]; ring
  have hf0 : ∀ y : E3, lam * |(f : E3 → ℝ) y| ≤ C₁ * t ^ (D.Δ - 3) * qT (L * t) x₀ y := fun y => by
    have h3 := hfb [] (Nat.zero_le _) y
    simp only [pw_nil, List.length_nil, pow_zero, mul_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    have h5 := mul_le_mul_of_nonneg_right (D.lm_T ht hL α) (mul_nonneg hC₁.le (qT_pos hT x₀ y).le)
    calc _ ≤ _ := h4
      _ = lam * (L * t)⁻¹ ^ (3 + α.length) * (C₁ * qT (L * t) x₀ y) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  refine ⟨lam • ml b f, lam • f - lam • ml b f, ?_, fun y => ?_, fun y hy => ?_, fun l hl y => ?_, fun y => ?_, fun y hy => ?_⟩
  · refine smul_cs (HasCompactSupport.intro (isCompact_closedBall x₀ d) fun y hy => ?_) _
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    show (b : E3 → ℝ) y * _ = 0
    rw [hb0 y hy, zero_mul]
  · show _ = lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y) + (lam * (f : E3 → ℝ) y - lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y)); ring
  · show lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y) = 0
    rw [hb0 y hy]; ring
  · -- 导数
    have hq := qT_pos hT x₀ y
    have hdt : C₂ / (d - d / 2) ≤ t⁻¹ := by
      rw [show d - d / 2 = d / 2 by ring, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ ht]
      have h6 : 2 * C₂ * t ≤ C * t := mul_le_mul_of_nonneg_right hCc ht.le
      linarith
    have hTt : (L * t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (le_mul_of_one_le_left ht.le hL)
    have hd2 : 0 < d - d / 2 := by linarith
    have b1 : Bdd {y} N 1 t⁻¹ b := hbB.mono (subset_univ _) le_rfl le_rfl zero_le_one (by positivity) hdt
    have b2 : Bdd {y} N (C₁ * (L * t)⁻¹ ^ (3 + α.length) * qT (L * t) x₀ y) t⁻¹ f := fun l hl z hz => by
      rw [Set.mem_singleton_iff.1 hz]
      exact (hfb l hl y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTt _) (by positivity))
    have h3 := Bdd.mul zero_le_one (by positivity) (by positivity) (by positivity) b1 b2 l hl y rfl
    rw [map_smul]
    show |lam * (pw l (ml b f) : E3 → ℝ) y| ≤ _
    rw [abs_mul, abs_of_pos hlam]
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    have h5 : (t⁻¹ + t⁻¹) ^ l.length ≤ 2 ^ N * t⁻¹ ^ l.length := by
      rw [← two_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
    have hv := vp_pos ht x₀ y
    calc _ ≤ _ := h4
      _ ≤ lam * (1 * (C₁ * (L * t)⁻¹ ^ (3 + α.length) * qT (L * t) x₀ y) * (2 ^ N * t⁻¹ ^ l.length)) := by gcongr
      _ = lam * (L * t)⁻¹ ^ (3 + α.length) * (C₁ * (2 ^ N * t⁻¹ ^ l.length)) * qT (L * t) x₀ y := by ring
      _ ≤ t ^ (D.Δ - 3) * (C₁ * (2 ^ N * t⁻¹ ^ l.length)) * (L ^ 4 * vp t x₀ y) := mul_le_mul (mul_le_mul_of_nonneg_right (D.lm_T ht hL α) (by positivity)) (qT_vp ht hL x₀ y) hq.le (by positivity)
      _ = (2 ^ N * C₁ * L ^ 4) * t ^ (D.Δ - 3) * t⁻¹ ^ l.length * vp t x₀ y := by ring
      _ ≤ _ := by gcongr
  · have h3 := hf0 y
    have hq := qT_pos hT x₀ y
    show |lam * (f : E3 → ℝ) y - lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y)| ≤ _
    have h4 : |lam * (f : E3 → ℝ) y - lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y)| = lam * |(f : E3 → ℝ) y| * |1 - (b : E3 → ℝ) y| := by
      rw [show lam * (f : E3 → ℝ) y - lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y) = lam * (f : E3 → ℝ) y * (1 - (b : E3 → ℝ) y) by ring, abs_mul, abs_mul, abs_of_pos hlam]
    have h5 : |1 - (b : E3 → ℝ) y| ≤ 2 := (abs_sub _ _).trans (by have := hbb y; rw [abs_one]; linarith)
    rw [h4]
    calc _ ≤ C₁ * t ^ (D.Δ - 3) * qT (L * t) x₀ y * 2 := mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
      _ = 2 * C₁ * t ^ (D.Δ - 3) * qT (L * t) x₀ y := by ring
      _ ≤ _ := by gcongr
  · show lam * (f : E3 → ℝ) y - lam * ((b : E3 → ℝ) y * (f : E3 → ℝ) y) = 0
    rw [hb1 y hy.le]; ring

end CD

end FC

end Flow

end ConformalPhi4
