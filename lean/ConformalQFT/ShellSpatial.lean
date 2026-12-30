import ConformalQFT.ShellBounds
import ConformalQFT.ShellFinite
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Decay in the physical mesh separation `distance z / L^k`. The first
diagonal term uses the full variance, including lengths below one. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap FourierTransform

private lemma tail_bound {q R C : ℝ} (hq : 1 ≤ q) (hR : 0 < R) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf : ∀ t > R, |f t| ≤ C * t^(-q)) :
    |∫ t in Ioi R, f t / t| ≤ C * R^(-q) := by
  have he : -q - 1 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt he hR
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (Integrable.const_mul hi C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)).trans ?_
  · have ht' : 0 < t := hR.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht', Real.rpow_sub_one ht'.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf t ht) ht'.le
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he hR, sub_add_cancel, neg_div_neg_eq]
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hq) hC

private lemma mesh_weight {H d q : ℝ} (hH : 0 < H) (hd : 0 ≤ d)
    (hq : q ∈ Icc (1:ℝ) 2) :
    H^q * (max H d)^(-q) ≤ 4 * (1 + d/H)^(-q) := by
  have hq' := zero_le_one.trans hq.1
  have hR : 0 < max H d := hH.trans_le (le_max_left _ _)
  have h : (1 + d/H) / 2 ≤ max H d / H := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div, le_div_iff₀ hH,
      add_mul, one_mul, div_mul_cancel₀ _ hH.ne']
    linarith [le_max_left H d, le_max_right H d]
  calc
    _ = (max H d / H)^(-q) := by
      rw [Real.div_rpow hR.le hH.le, Real.rpow_neg hH.le, div_inv_eq_mul, mul_comm]
    _ ≤ ((1 + d/H) / 2)^(-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hq')
    _ = 2^q * (1 + d/H)^(-q) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq.2).trans_eq
        (by rw [Real.rpow_two]; norm_num)

private lemma skip_short {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    {s L : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hL : 1 ≤ L) {k : ℕ} {z : Site}
    (hne : ¬(k = 0 ∧ z = 0)) {ℓ : ℝ} (hl : lower L k < ℓ)
    (hshort : ℓ ≤ max (L^k) (distance z : ℝ)) : kernel F s ℓ z = 0 := by
  have hpos := (lower_nonneg hL k).trans_lt hl
  rcases le_max_iff.mp hshort with h | h
  · by_cases hk : k = 0
    · subst k
      rw [pow_zero] at h
      exact diagonal_below_one hB hF hs ⟨hpos,h⟩ z (fun hz => hne ⟨rfl,hz⟩)
    rw [lower, if_neg hk] at hl
    exact (not_le.mpr hl h).elim
  exact finite_range hB hF hs hpos z (by linarith)

private lemma block_decay {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    {s L C : ℝ} (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L) (hC : 0 < C)
    (hb : ∀ ℓ ≥ (1:ℝ), ∀ z : Site, |kernel F s ℓ z| ≤ C * ℓ^(2*s-3))
    {k : ℕ} {z : Site} (hne : ¬(k = 0 ∧ z = 0))
    {A : Set ℝ} (hm : MeasurableSet A) (hA : A ⊆ Ioi (lower L k)) :
    let Δ := (3-2*s)/2
    |block F s Δ L k A z| ≤ 4 * C * (1+(distance z:ℝ)/L^k)^(-2*Δ) := by
  intro Δ
  let q := 2*Δ
  let R := max (L^k) (distance z : ℝ)
  have hq : q ∈ Icc (1:ℝ) 2 := by
    unfold q Δ
    constructor <;> linarith [hs.1,hs.2]
  have he : 2*s-3 = -q := by unfold q Δ; ring
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hH := one_le_pow₀ hL (n := k)
  have hR : 1 ≤ R := hH.trans (le_max_left _ _)
  let f := A.indicator (fun ℓ => kernel F s ℓ z)
  have hf (ℓ : ℝ) (hℓ : R < ℓ) : |f ℓ| ≤ C * ℓ^(-q) := by
    by_cases ha : ℓ ∈ A
    · rw [show f ℓ = kernel F s ℓ z from indicator_of_mem ha _, ← he]
      exact hb ℓ (hR.trans hℓ.le) z
    have := zero_lt_one.trans (hR.trans_lt hℓ)
    rw [show f ℓ = 0 from indicator_of_notMem ha _, abs_zero]
    positivity
  have hint : (∫ ℓ in A, kernel F s ℓ z / ℓ) = ∫ ℓ in Ioi R, f ℓ / ℓ := by
    have heq (ℓ : ℝ) : A.indicator (fun t => kernel F s t z / t) ℓ = f ℓ / ℓ := by
      by_cases ha : ℓ ∈ A <;> simp [f, ha]
    rw [← integral_indicator hm]
    simp_rw [heq]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ => ?_
    by_cases ha : ℓ ∈ A
    · rw [show f ℓ = kernel F s ℓ z from indicator_of_mem ha _,
        skip_short hB hF hs' hL hne (hA ha) (le_of_not_gt hℓ), zero_div]
    rw [show f ℓ = 0 from indicator_of_notMem ha _, zero_div]
  have hpos := zero_lt_one.trans_le hH
  rw [block, hint, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _), neg_mul]
  refine (mul_le_mul_of_nonneg_left (tail_bound hq.1 (zero_lt_one.trans_le hR) hC.le hf)
    (Real.rpow_pos_of_pos hpos q).le).trans ?_
  calc
    _ = C * ((L^k)^q * R^(-q)) := by ring
    _ ≤ C * (4 * (1+(distance z:ℝ)/L^k)^(-q)) :=
      mul_le_mul_of_nonneg_left (mesh_weight hpos (Nat.cast_nonneg _) hq) hC.le
    _ = _ := by unfold q; ring

private lemma initial_diagonal (F : 𝓢(ℝ,ℝ)) (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {s L : ℝ} (hs : s ∈ Ioo (3/4:ℝ) 1) (hL : 1 ≤ L) (Δ : ℝ) :
    |covariance F s Δ L 0 0| + |fluctuation F s Δ L 0 0| ≤ 2 * variance s := by
  have hm := F.continuous.measurable
  have hc (k : ℕ) : 0 ≤ covariance F s Δ L k 0 := by
    simpa using covariance_positive hs hm hn Δ hL k 1 (fun _ => 0) (fun _ => 1)
  have hf : 0 ≤ fluctuation F s Δ L 0 0 := by
    simpa using fluctuation_positive hs hm hn Δ hL 0 1 (fun _ => 0) (fun _ => 1)
  have he := split hs hm hn Δ hL 0 0
  have hpos := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) (-2*Δ)) (hc 1)
  rw [abs_of_nonneg (hc 0), abs_of_nonneg hf, covariance_zero hs hm hn, full_zero]
  rw [covariance_zero hs hm hn, full_zero] at he
  linarith

/-- Uniform spatial decay in lattice units, including the full initial
covariance and the first fluctuation at the origin. -/
theorem spatial_decay {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)} (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ z : Site,
      let Δ := (3-2*s)/2
      |covariance F s Δ L k z| + |fluctuation F s Δ L k z| ≤
        C * (1+(distance z:ℝ)/L^k)^(-2*Δ) := by
  obtain ⟨C,hC,hb⟩ := kernel_bound F
  obtain ⟨_,_,V,hV,hv⟩ := variance_bound
  refine ⟨8*C+2*V, by positivity, ?_⟩
  intro s hs L hL k z Δ
  by_cases hz : k = 0 ∧ z = 0
  · obtain ⟨rfl,rfl⟩ := hz
    have hs' : s ∈ Ioo (3/4:ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    simp only [distance, Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero,
      Nat.cast_zero, zero_div, add_zero, Real.one_rpow, mul_one]
    exact (initial_diagonal F hn hs' hL Δ).trans (by linarith [(hv s hs').2.2.2])
  have h₁ := block_decay hB hF hs hL hC (hb s ⟨hs.1.le, hs.2⟩) hz
    measurableSet_Ioi Subset.rfl
  have h₂ := block_decay hB hF hs hL hC (hb s ⟨hs.1.le, hs.2⟩) hz
    (A := Ioc (lower L k) (L^(k+1))) measurableSet_Ioc Ioc_subset_Ioi_self
  have hl := zero_lt_one.trans_le hL
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ConformalQFT.Lattice.Shell
