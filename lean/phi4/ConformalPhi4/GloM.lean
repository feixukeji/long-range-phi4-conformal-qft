/-
由各点的二阶矩得到最粗的场的范数 `b_P` 的二阶矩（Sobolev 不等式）。
-/
import ConformalPhi4.GloL

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 截断函数的导数的界。 -/
lemma cutP_bdd (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ z : E3, Bdd univ n C t⁻¹ (cutP t z) := by
  obtain ⟨M, hM1, hM⟩ := st_bdd n
  refine ⟨M ^ 6 * 6 ^ n, ?_, fun t ht z => ?_⟩
  · have h1 : (1 : ℝ) ≤ M ^ 6 := one_le_pow₀ hM1
    have h2 : (1 : ℝ) ≤ 6 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  have hs : ∀ (k : Fin 3) (β : ℝ), Bdd univ n M t⁻¹ (st1 k t⁻¹ β) := fun k β => by
    have := g1d_bdd n Real.smoothTransition.contDiff hM k t⁻¹ β
    rwa [abs_of_pos ht'] at this
  have hs' : ∀ (k : Fin 3) (β : ℝ), Bdd univ n M t⁻¹ (st1 k (-t⁻¹) β) := fun k β => by
    have := g1d_bdd n Real.smoothTransition.contDiff hM k (-t⁻¹) β
    rwa [abs_neg, abs_of_pos ht'] at this
  have hM0 : 0 ≤ M := by linarith
  have hp : ∀ (k : Fin 3) (β β' : ℝ), Bdd univ n (M * M) (t⁻¹ + t⁻¹) (ml (st1 k (-t⁻¹) β) (st1 k t⁻¹ β')) := fun k β β' => Bdd.mul hM0 hM0 ht'.le ht'.le (hs' k β) (hs k β')
  have h1 := Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) (hp 0 (2 + z 0 / t) (2 - z 0 / t)) (Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) (hp 1 (2 + z 1 / t) (2 - z 1 / t)) (hp 2 (2 + z 2 / t) (2 - z 2 / t)))
  intro l hl x hx
  refine (h1 l hl x hx).trans ?_
  have e : t⁻¹ + t⁻¹ + (t⁻¹ + t⁻¹ + (t⁻¹ + t⁻¹)) = 6 * t⁻¹ := by ring
  rw [e, mul_pow]
  have h2 : (6 : ℝ) ^ l.length ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) hl
  calc _ = M ^ 6 * 6 ^ l.length * t⁻¹ ^ l.length := by ring
    _ ≤ _ := by gcongr

/-- `z` 附近的方体。 -/
def bx2 (t : ℝ) (z : E3) : Set E3 := Set.pi univ fun k => Icc (z k - 2 * t) (z k + 2 * t)

lemma bx2_meas (t : ℝ) (z : E3) : MeasurableSet (bx2 t z) := MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma bx2_vol {t : ℝ} (ht : 0 < t) (z : E3) : volume (bx2 t z) = ENNReal.ofReal (64 * t ^ 3) := by
  unfold bx2
  rw [volume_pi_pi]
  simp only [Real.volume_Icc]
  have e : ∀ x : Fin 3, ENNReal.ofReal (z x + 2 * t - (z x - 2 * t)) = ENNReal.ofReal (4 * t) := fun x => by congr 1; ring
  simp only [e]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith)]
  congr 1; ring

lemma cutP_out {t : ℝ} (ht : 0 < t) (z : E3) {x : E3} (hx : x ∉ bx2 t z) : ∀ l, (pw l (cutP t z) : E3 → ℝ) x = 0 := by
  have hU : IsOpen (bx2 t z)ᶜ := (isClosed_set_pi fun k _ => isClosed_Icc).isOpen_compl
  have h0 : ∀ y ∈ (bx2 t z)ᶜ, (cutP t z : E3 → ℝ) y = 0 := fun x hx => by
    rw [bx2, mem_compl_iff, Set.mem_pi] at hx
    push Not at hx
    obtain ⟨k, _, hk⟩ := hx
    rw [cutP_apply ht]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + (x k - z k) / t), mul_zero]
      have : (x k - z k) / t ≤ -2 := by rw [div_le_iff₀ ht]; linarith
      linarith
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - (x k - z k) / t), zero_mul]
      have : 2 ≤ (x k - z k) / t := by rw [le_div_iff₀ ht]; linarith
      linarith
  exact fun l => pw_loc hU h0 l x hx

/-- `Σ_l (t^{Δ+|l|} ∂^l B(y))²`。 -/
noncomputable def sq2 (D : CD) (n : ℕ) (t : ℝ) (B : Sm) (y : E3) : ℝ := ∑ l ∈ wds n, (D.lm t l * (pw l B : E3 → ℝ) y) ^ 2

/-- **Sobolev 不等式。** -/
theorem bn_sob (D : CD) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (z : E3) (B : Sm), ENNReal.ofReal (bn D.Δ n t z B ^ 2) ≤ ENNReal.ofReal (C * t⁻¹ ^ 3) * ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 D (n + 3) t B y) := by
  obtain ⟨A, hA1, hA⟩ := cutP_bdd (n + 3)
  have hA0 : 0 < A := by linarith
  set c₁ := (wds n).card * (A * 2 ^ (n + 3)) with hc₁
  have hw0 : 0 < ((wds n).card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨[], mem_wds.2 (Nat.zero_le _)⟩
  have hw3 : 0 < ((wds (n + 3)).card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨[], mem_wds.2 (Nat.zero_le _)⟩
  refine ⟨64 * c₁ ^ 2 * (wds (n + 3)).card, by positivity, fun t ht z B => ?_⟩
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  set β : E3 → ℝ := fun y => ∑ l ∈ wds (n + 3), |D.lm t l * (pw l B : E3 → ℝ) y| with hβ
  have hβ0 : ∀ y, 0 ≤ β y := fun y => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hβm : Measurable β := Finset.measurable_sum _ fun l _ => ((sm_m _).const_mul _).abs
  have hBb : ∀ y : E3, Bdd {y} (n + 3) (t ^ (-D.Δ) * β y) t⁻¹ B := fun y l hl x hx => by
    rw [Set.mem_singleton_iff.1 hx]
    have h1 : |D.lm t l * (pw l B : E3 → ℝ) y| ≤ β y := Finset.single_le_sum (f := fun l => |D.lm t l * (pw l B : E3 → ℝ) y|) (fun _ _ => abs_nonneg _) (mem_wds.2 hl)
    rw [abs_mul, abs_of_pos (D.lm_pos ht l)] at h1
    have h2 : t ^ (-D.Δ) * t⁻¹ ^ l.length * D.lm t l = 1 := by
      rw [lm, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_zero t]; congr 1; ring
    calc _ = t ^ (-D.Δ) * t⁻¹ ^ l.length * D.lm t l * |(pw l B : E3 → ℝ) y| := by rw [h2, one_mul]
      _ = t ^ (-D.Δ) * t⁻¹ ^ l.length * (D.lm t l * |(pw l B : E3 → ℝ) y|) := by ring
      _ ≤ t ^ (-D.Δ) * t⁻¹ ^ l.length * β y := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hS := bx2_meas t z
  -- 每一项
  have h1 : ∀ l ∈ wds n, ENNReal.ofReal (D.lm t l) * Nl l (ml (cutP t z) B) ≤ ENNReal.ofReal (A * 2 ^ (n + 3) * t⁻¹ ^ 3) * ∫⁻ y in bx2 t z, ENNReal.ofReal (β y) := fun l hl => by
    have hl' := mem_wds.1 hl
    have hlen : (d3 ++ l).length = 3 + l.length := by rw [List.length_append]; rfl
    have hlm := D.lm_pos ht l
    unfold Nl
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ bx2 t z
    · rw [indicator_of_mem hy, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hlm.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb0 : 0 ≤ t ^ (-D.Δ) * β y := mul_nonneg (by positivity) (hβ0 y)
      have h2 := Bdd.mul hA0.le hb0 ht'.le ht'.le ((hA t ht z).mono (subset_univ _) le_rfl le_rfl hA0.le ht'.le le_rfl : Bdd {y} (n + 3) A t⁻¹ (cutP t z)) (hBb y) (d3 ++ l) (by omega) y rfl
      rw [hlen, ← two_mul, mul_pow] at h2
      have h3 : (2 : ℝ) ^ (3 + l.length) ≤ 2 ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : D.lm t l * t ^ (-D.Δ) * t⁻¹ ^ (3 + l.length) = t⁻¹ ^ 3 := by
        have : D.lm t l * t ^ (-D.Δ) * t⁻¹ ^ l.length = 1 := by
          rw [lm, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_zero t]; congr 1; ring
        rw [pow_add, mul_comm (t⁻¹ ^ 3), ← mul_assoc, this, one_mul]
      calc _ ≤ D.lm t l * (A * (t ^ (-D.Δ) * β y) * (2 ^ (3 + l.length) * t⁻¹ ^ (3 + l.length))) := mul_le_mul_of_nonneg_left h2 hlm.le
        _ = A * 2 ^ (3 + l.length) * (D.lm t l * t ^ (-D.Δ) * t⁻¹ ^ (3 + l.length)) * β y := by ring
        _ = A * 2 ^ (3 + l.length) * t⁻¹ ^ 3 * β y := by rw [h4]
        _ ≤ _ := by have := hβ0 y; gcongr
    · rw [indicator_of_notMem hy]
      have hU : IsOpen (bx2 t z)ᶜ := (isClosed_set_pi fun k _ => isClosed_Icc).isOpen_compl
      have h2 : ∀ x ∈ (bx2 t z)ᶜ, (ml (cutP t z) B : E3 → ℝ) x = 0 := fun x hx => by
        have h3 := cutP_out ht z hx []
        show (cutP t z : E3 → ℝ) x * _ = 0
        rw [show (cutP t z : E3 → ℝ) x = 0 from h3, zero_mul]
      rw [pw_loc hU h2 (d3 ++ l) y hy]; simp
  -- 求和
  set I := ∫⁻ y in bx2 t z, ENNReal.ofReal (β y) with hI
  have h2 : ENNReal.ofReal (bn D.Δ n t z B) ≤ ENNReal.ofReal (c₁ * t⁻¹ ^ 3) * I := by
    show ENNReal.ofReal (∑ l ∈ wds n, D.lm t l * (Nl l (ml (cutP t z) B)).toReal) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (D.lm_pos ht l).le ENNReal.toReal_nonneg]
    have h3 : ∀ l ∈ wds n, ENNReal.ofReal (D.lm t l * (Nl l (ml (cutP t z) B)).toReal) ≤ ENNReal.ofReal (A * 2 ^ (n + 3) * t⁻¹ ^ 3) * I := fun l hl => by
      rw [ENNReal.ofReal_mul (D.lm_pos ht l).le]
      exact (mul_le_mul_right ENNReal.ofReal_toReal_le _).trans (h1 l hl)
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 2; rw [hc₁]; ring
  have h3 : I ^ 2 ≤ ENNReal.ofReal (64 * t ^ 3) * ∫⁻ y in bx2 t z, ENNReal.ofReal (β y) ^ 2 := by
    have := cs_wt (μ := volume.restrict (bx2 t z)) (w := fun _ => 1) (f := fun y => ENNReal.ofReal (β y)) measurable_const hβm.ennreal_ofReal
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, bx2_vol ht] at this
    exact this
  have h4 : ∫⁻ y in bx2 t z, ENNReal.ofReal (β y) ^ 2 ≤ ENNReal.ofReal (wds (n + 3)).card * ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 D (n + 3) t B y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_pow (hβ0 y), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := sq_sum_le_card_mul_sum_sq (s := wds (n + 3)) (f := fun l => |D.lm t l * (pw l B : E3 → ℝ) y|)
    simp only [sq_abs] at this
    exact this
  have hbn := bn_nonneg (Δ := D.Δ) (n := n) ht.le z B
  rw [ENNReal.ofReal_pow hbn]
  calc _ ≤ (ENNReal.ofReal (c₁ * t⁻¹ ^ 3) * I) ^ 2 := pow_le_pow_left' h2 2
    _ = ENNReal.ofReal (c₁ * t⁻¹ ^ 3) ^ 2 * I ^ 2 := mul_pow _ _ _
    _ ≤ ENNReal.ofReal (c₁ * t⁻¹ ^ 3) ^ 2 * (ENNReal.ofReal (64 * t ^ 3) * (ENNReal.ofReal (wds (n + 3)).card * ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 D (n + 3) t B y))) :=
      mul_le_mul_right (h3.trans (mul_le_mul_right h4 _)) _
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2; field_simp

end FC

end Flow

end ConformalPhi4
